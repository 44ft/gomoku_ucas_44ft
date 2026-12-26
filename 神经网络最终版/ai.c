
#include "ai.h"
#include "board.h"
#include "game.h"
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <stdint.h>
#ifdef _WIN32
#include <windows.h>
#endif

#define ai_hash_size 1048576
#define ai_hash_mask (ai_hash_size - 1)
#define ai_mate 10000000
#define ai_infinity 20000000
#define ai_root_width 18          //根节点保留的候选数
#define ai_search_width 12        //内部节点保留的候选数
#define ai_max_depth 20
#define ai_max_ply 24

//棋型等级，数值越大表示威胁越强
enum {
    ai_none, ai_two, ai_three, ai_open_three,
    ai_four, ai_open_four, ai_five
};

//四方向：横、竖、右下斜、右上斜
const int dx[4] = {0,1,1,1};
const int dy[4] = {1,0,1,-1};

//单线棋型表：中心为落子，两侧各四格，16 位编号直接查表
// 普通候选的两色棋型分放在一个整数的低、高 16 位，四方向求和互不进位。
uint32_t LinePair[65536];
unsigned char LineTable[65536];
int table_ready;

//置换表：局面编号 -> 分数、深度、边界类型、最佳走法
typedef struct {
    uint64_t key;
    int score;
    short depth;
    unsigned char bound;
    unsigned char move;
} HashEntry;
HashEntry HashTable[ai_hash_size];


//Zobrist随机数，落子时异或即可更新局面编号
uint64_t HashStone[2][256];
uint64_t PositionKey;

//增量棋型：落子只更新受影响的四条线，撤子时对称恢复
int PatternKey[16][16][4];
int PatternActive;
unsigned Vacant[16];
// 按行维护邻域和威胁
unsigned Nearby[16];
unsigned Tactical[2][16];
// 记录可能成五、成四的空点，供末层直接生成进攻和防守。
unsigned Pressure[2][16];

//从位图中取出最低位的列号，避免每次都从1开始遍历
int TakeColumn(unsigned *bits){
    unsigned value = *bits;
    *bits &= value - 1;//清除最低位的1
#ifdef __GNUC__
    return __builtin_ctz(value);
#else
    int col = 1;
    while(!(value & (1u << col))) col++;
    return col;
#endif
}
int SearchStones;//当前搜索局面里的棋子数量

//模型状态：整盘的棋型编号与分级计数，落子后只重算周围点
unsigned char ModelMemo[2][177147];
unsigned char ModelLine[2][1048576];
unsigned short ModelCodes[14][14][14][14];
int ModelPolicy[2][16][16][2];
unsigned char ForcingValue[2][16][16];
// 单点分值不超过 15000，棋盘总分仍用 int 累加。
typedef struct {
    short value;
    short own;
    short defend;
    short stage;
} ModelCell;
ModelCell PointScores[2][2380];
ModelCell StateCells[2][16][16];
int StateCounts[2][14];
int StateBlackValue;
int StateRule = 1;

void InitModelState();
// 每个点分别记录横、竖和两条斜线的棋型，落子只更新受影响的一条。
unsigned char Direction[2][16][16][4];
void RefreshModelPoint(int row, int col, int axis);

//把一条十一格线归类；strict 用于黑棋禁手，额外区分长连
int ModelPattern(int line[11], int strict){
    int key = 0;
    for(int i = 0; i < 11; i++) key = key * 3 + line[i];
    if(ModelMemo[strict][key] != 255) return ModelMemo[strict][key];
    //先把中心点所在的连续可用区域找出来
    int left = 5;
    int right = 5;
    while(left > 0 && line[left - 1] != 2) left--;
    while(right < 10 && line[right + 1] != 2) right++;
    int first = 5;
    int last = 5;
    while(first > 0 && line[first - 1] == 1) first--;
    while(last < 10 && line[last + 1] == 1) last++;
    int type = 0;
    if(strict && last - first + 1 >= 6) type = 1;
    else if(last - first + 1 >= 5) type = 13;
    else if(right - left + 1 >= 5){
        int counts[14] = {0};
        int wins[2] = {0};
        for(int i = left; i <= right; i++){
            if(line[i] != 0) continue;
            int shifted[11];
            for(int j = 0; j < 11; j++){
                int x = j + i - 5;
                shifted[j] = x >= 0 && x <= 10 ? line[x] : 2;
            }
            shifted[5] = 1;
            int next = ModelPattern(shifted,strict);
            if(next == 13 && counts[13] < 2) wins[counts[13]] = i;
            counts[next]++;
        }
        //两个成五点就是活四；黑棋如果补成六连，就按长连处理
        if(counts[13] >= 2) type = strict && wins[1] - wins[0] < 5 ? 1 : 12;
        else if(counts[13]) type = 11;
        else if(counts[12] >= 2) type = 10;
        else if(counts[12]) type = 9;
        else if(counts[11]) type = 8;
        else if(counts[9] + counts[10] >= 4) type = 7;
        else if(counts[9] + counts[10] >= 3) type = 6;
        else if(counts[9] + counts[10]) type = 5;
        else if(counts[8]) type = 4;
        else if(counts[5] + counts[6] + counts[7]) type = 3;
        else if(counts[4]) type = 2;
    }
    ModelMemo[strict][key] = (unsigned char)type;
    return type;
}

//把四个方向的单线棋型合成一个整体等级（13 胜、1 禁手长连、12 活四……）
int ModelGroup(int types[4], int strict){
    //统计四个方向的棋型数量
    int n[14] = {0};
    for(int i = 0; i < 4; i++) n[types[i]]++;
    int two = n[5] + n[6] + n[7];
    int three = n[9] + n[10];
    if(n[13]) return 13;
    if(strict && (n[1] || n[11] + n[12] >= 2 || three >= 2)) return 1;
    if(n[12] || n[11] >= 2) return 12;
    if(n[11]) return three ? 11 : n[8] || two ? 10 : 9;
    if(three) return three >= 2 ? 8 : n[8] || two ? 7 : 6;
    if(n[8] && (n[8] >= 2 || two)) return 5;
    if(two >= 2) return 4;
    if(n[8]) return 3;
    return two ? 2 : 0;
}

// 四方向从弱到强排列。全盘评价用较平缓的分差，排序优先处理紧迫的攻防。
ModelCell ScorePoint(int a, int b, int c, int d, int strict){
    int types[4] = {a,b,c,d};
    int stage = ModelGroup(types,strict);
    // 0 无形，1 长连，2~4 弱连接，5~7 二，8 眠三，9~10 活三，11~13 四至五。
    const int potential[14] = {0,0,0,1,2,3,6,9,11,22,30,36,220,450};
    const int priority[14] = {0,0,1,3,6,10,20,32,40,110,150,190,2600,5000};
    if(stage == 1) return (ModelCell){0,0,0,stage};
    int value = potential[d] + potential[c] + (potential[b] + potential[a]) / 2;
    int order = priority[d] + priority[c] + (priority[b] + priority[a]) / 2;
    // 交叉点能同时展开两路。四三、双三优先核实，胜负仍由搜索判断。
    if(c >= 5 && d < 12){
        value += potential[c];
        order += priority[c] * 2;
    }
    if(stage == 8 || stage == 11){
        value += stage == 11 ? 145 : 95;
        order += stage == 11 ? 1600 : 1050;
    }
    if(stage == 12 && d < 12){
        value += 180;
        order += 2600;
    }
    int defend = d >= 9 ? order * 9 / 10 : order * 3 / 4;
    return (ModelCell){value,order,defend,stage};
}

//统计一个整数里有多少个1，用来判断一条线上已有几颗棋子
int BitCount(int bits){
    int count = 0;
    while(bits){
        bits &= bits - 1;
        count++;
    }
    return count;
}

//一段九格里落子即成五的空点
int LineWins(int own, int blocked){
    int points = 0;
    for(int start = 0; start <= 4; start++){
        int window = 31 << start;
        if(!(blocked & window) && BitCount(own & window) == 4) points |= window & ~own;
    }
    return points;
}

//把一条九格线的分布转成棋型，0为空，1为己方，2为对方或者边界
int LinePattern(int line[9]){
    int own = 0;
    int blocked = 0;
    int most = 0;
    for(int i = 0; i < 9; i++){
        if(line[i] == 1) own |= 1 << i;
        else if(line[i] != 0) blocked |= 1 << i;
    }
    for(int start = 0; start <= 4; start++){
        int window = 31 << start;
        int stones = BitCount(own & window);
        if(!(blocked & window) && stones > most) most = stones;
    }
    //先看有没有成五，再看能不能形成活四或冲四
    if(most == 5) return ai_five;
    int wins = BitCount(LineWins(own,blocked));
    if(wins >= 2) return ai_open_four;
    if(wins == 1) return ai_four;
    if(most < 3) return most == 2 ? ai_two : ai_none;
    //没有四的时候，再看能不能补成活三
    for(int i = 0; i < 9; i++){
        if((own | blocked) & (1 << i)) continue;
        if(BitCount(LineWins(own | (1 << i),blocked)) >= 2) return ai_open_three;
    }
    return ai_three;
}

void InitImpacts();

//一次性建表：棋型查表、模型编码表、Zobrist 随机数
void AiInit(){
    if(table_ready) return;
    memset(ModelMemo,255,sizeof ModelMemo);
    memset(ModelLine,255,sizeof ModelLine);
    // 交换一对逆序的方向后，编号一定已经建好。每种排列直接指向同一份评分。
    int code = 0;
    for(int a = 0; a < 14; a++){
        for(int b = 0; b < 14; b++){
            for(int c = 0; c < 14; c++){
                for(int d = 0; d < 14; d++){
                    unsigned short *id = &ModelCodes[a][b][c][d];
                    if(a > b) *id = ModelCodes[b][a][c][d];
                    else if(b > c) *id = ModelCodes[a][c][b][d];
                    else if(c > d) *id = ModelCodes[a][b][d][c];
                    else{
                        *id = (unsigned short)code;
                        PointScores[0][code] = ScorePoint(a,b,c,d,0);
                        PointScores[1][code] = ScorePoint(a,b,c,d,1);
                        code++;
                    }
                }
            }
        }
    }
    //8 格各取空、本方、对方、边界四种状态，共 65536 种，不需要训练
    for(int key = 0; key < 65536; key++){
        int line[9];
        int value = key;
        line[4] = 1;
        for(int i = 8; i >= 0; i--){
            if(i == 4) continue;
            line[i] = value % 4;
            value /= 4;
        }
        LineTable[key] = (unsigned char)LinePattern(line);
    }
    // 每个方向最多先记 10000 分，总和上限 40000。遇到高分再做准确复核。
    const unsigned plain[7] = {0,10,100,1000,10000,10000,10000};
    for(unsigned key = 0; key < 65536; key++){
        unsigned reverse = ((key & 0x5555) << 1) | ((key & 0xaaaa) >> 1);
        LinePair[key] = plain[LineTable[key]] | (plain[LineTable[reverse]] << 16);
    }
    uint64_t seed = UINT64_C(2026120601);
    for(int side = 0; side < 2; side++){
        for(int point = 0; point < 256; point++){
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            HashStone[side][point] = seed;
        }
    }
    InitImpacts();
    table_ready = 1;
}

//以 (row,col) 为中心，把一条线上两侧各五格压成一个编号
int PointKey(int row, int col, int direction){
    int key = 0;
    for(int i = -5; i <= 5; i++){
        if(i == 0) continue;
        int piece = GetPiece(row + i * dx[direction],col + i * dy[direction]);
        int state = piece == -1 ? 3 : piece;
        key = key * 4 + state;
    }
    return key;
}

//查一个方向的单线棋型；白棋把黑白状态交换后查同一张表
int PointPattern(int row, int col, int player, int direction){
    int key = (PatternActive ? PatternKey[row][col][direction] : PointKey(row,col,direction)) >> 2 & 65535;
    if(player == 2) key = ((key & 0x5555) << 1) | ((key & 0xaaaa) >> 1);
    return LineTable[key];
}

// 一行空点用一个整数。只合并五行的邻域，撤子时沿用搜索现场中的邻域。
void AddNeighbors(int row, int col){
    SearchStones++;
    //只把周围两格以内的空点作为候选
    unsigned area = (31u << col) >> 2;
    Vacant[row] &= ~(1u << col);
    for(int x = row - 2; x <= row + 2; x++){
        if(x >= 1 && x <= 15) Nearby[x] = (Nearby[x] | area) & Vacant[x];
    }
}

//每轮搜索开始时从真实棋盘建立一次增量状态
void InitPatterns(){
    for(int row = 1; row <= 15; row++) Vacant[row] = 0xfffeu;
    memset(Nearby,0,sizeof Nearby);
    SearchStones = 0;
    for(int row = 1; row <= 15; row++){
        for(int col = 1; col <= 15; col++){
            if(GetPiece(row,col)) AddNeighbors(row,col);
            for(int i = 0; i < 4; i++) PatternKey[row][col][i] = PointKey(row,col,i);
        }
    }
    //整盘棋型状态最后统一初始化
    InitModelState();
}

// 每个位置至多改变四条线、每条线十个邻点。只保存发生棋型变化的评分。
typedef struct {
    unsigned char row,col,side,axis,type;
    ModelCell cell;
} Change;
//保存落子前的现场，撤销时恢复
typedef struct {
    unsigned nearby[16],tactical[2][16],pressure[2][16];
    int counts[2][14],value,size;
    Change changes[82];
} Snapshot;
Snapshot Saved[225];
Snapshot *Saving;

//落子前保存当前局面，搜索结束或撤销时恢复
void SavePosition(){
    Saving = &Saved[SearchStones];
    Saving->size = 0;
    Saving->value = StateBlackValue;
    memcpy(Saving->nearby,Nearby,sizeof Nearby);
    memcpy(Saving->counts,StateCounts,sizeof StateCounts);
    memcpy(Saving->pressure,Pressure,sizeof Pressure);
    memcpy(Saving->tactical,Tactical,sizeof Tactical);
}

//撤销落子后恢复保存的现场
void RestorePosition(){
    Snapshot *p = &Saved[SearchStones];
    StateBlackValue = p->value;
    memcpy(Nearby,p->nearby,sizeof Nearby);
    memcpy(StateCounts,p->counts,sizeof StateCounts);
    memcpy(Pressure,p->pressure,sizeof Pressure);
    memcpy(Tactical,p->tactical,sizeof Tactical);
    for(int i = 0; i < p->size; i++){
        Change m = p->changes[i];
        StateCells[m.side][m.row][m.col] = m.cell;
        Direction[m.side][m.row][m.col][m.axis] = m.type;
    }
}

// 每个落点会影响哪些线、改变编号的哪两位，启动时统一列出。
typedef struct {
    unsigned char row,col,axis,shift;
} Impact;
Impact Affected[16][16][40];
int Impacts[16][16];
void InitImpacts(){
    for(int r = 1; r <= 15; r++){
        for(int c = 1; c <= 15; c++){
            for(int d = 0; d < 4; d++){
                for(int i = -5; i <= 5; i++){
                    int x = r - i * dx[d], y = c - i * dy[d];
                    if(!i || x < 1 || x > 15 || y < 1 || y > 15) continue;
                    int shift = (9 - (i < 0 ? i + 5 : i + 4)) * 2;
                    Affected[r][c][Impacts[r][c]++] = (Impact){x,y,d,shift};
                }
            }
        }
    }
}

//落子或撤子后同步更新附近棋型，piece为0表示撤子
void UpdatePatterns(int row, int col, int piece){
    if(piece){
        SavePosition();
        AddNeighbors(row,col);
        RefreshModelPoint(row,col,-1);
    }
    else{
        SearchStones--;
        Vacant[row] |= 1u << col;
    }
    for(int i = 0; i < Impacts[row][col]; i++){
        Impact m = Affected[row][col][i];
        int *key = &PatternKey[m.row][m.col][m.axis];
        *key = (*key & ~(3 << m.shift)) | (piece << m.shift);
        if(piece && (Vacant[m.row] & (1u << m.col))){
            RefreshModelPoint(m.row,m.col,m.axis);
        }
    }
    Saving = NULL;
    if(!piece) RestorePosition();
    PatternActive = 0;
}

//黑棋用十一格辨认长连，其余用九格；四方向组合后查现成评分表
int DirectionType(int key, int player, int strict){
    if(player == 2) key = ((key & 0x55555) << 1) | ((key & 0xaaaaa) >> 1);
    if(!strict) key = (key & 0x3fffc) | 0xc0003;
    if(ModelLine[strict][key] == 255){
        int line[11];
        line[5] = 1;
        for(int i = 0; i < 11; i++){
            if(i == 5) continue;
            int index = i < 5 ? i : i - 1;
            int state = key >> ((9 - index) * 2) & 3;
            line[i] = state == 0 ? 0 : state == 1 ? 1 : 2;
        }
        ModelLine[strict][key] = (unsigned char)ModelPattern(line,strict);
    }
    return ModelLine[strict][key];
}

//把四个方向的棋型组合成整体评分
ModelCell CombineDirections(const unsigned char line[4], int strict){
    int code = ModelCodes[line[0]][line[1]][line[2]][line[3]];
    return PointScores[strict][code];
}

// 单独评分时仍从四个方向计算，临时试落不会改变搜索的缓存。
ModelCell ModelValue(int row, int col, int player, int forbid){
    unsigned char line[4];
    int strict = player == 1 && forbid == 1;
    for(int axis = 0; axis < 4; axis++){
        int key = PatternActive ? PatternKey[row][col][axis] : PointKey(row,col,axis);
        line[axis] = DirectionType(key,player,strict);
    }
    return CombineDirections(line,strict);
}

// 初始化时重建四条线。邻点棋型不变时，评分和威胁也不变。
void RefreshModelPoint(int row, int col, int axis){
    int empty = axis >= 0 || !GetPiece(row,col);
    for(int side = 0; side < 2; side++){
        ModelCell *old = &StateCells[side][row][col];
        ModelCell current = {0,0,0,14};
        int d = axis < 0 ? 0 : axis;
        unsigned char before = Direction[side][row][col][d];
        if(empty){
            unsigned char *line = Direction[side][row][col];
            int strict = !side && StateRule == 1;
            if(axis >= 0){
                int type = DirectionType(PatternKey[row][col][axis],side+1,strict);
                if(line[axis] == type) continue;
                line[axis] = type;
            }
            else{
                for(int i = 0; i < 4; i++) line[i] = DirectionType(PatternKey[row][col][i],side+1,strict);
            }
            current = CombineDirections(line,strict);
        }
        if(Saving){
            Saving->changes[Saving->size++] = (Change){row,col,side,d,before,*old};
        }
        if(old->stage < 14) StateCounts[side][old->stage]--;
        int sign = side == 0 ? 1 : -1;
        StateBlackValue -= sign * old->value;
        *old = current;
        if(current.stage == 12 || current.stage == 13 || current.stage == 1){
            Tactical[side][row] |= 1u << col;
        }
        else Tactical[side][row] &= ~(1u << col);
        if(current.stage == 1 || (current.stage >= 9 && current.stage <= 13)){
            Pressure[side][row] |= 1u << col;
        }
        else Pressure[side][row] &= ~(1u << col);
        StateBlackValue += sign * current.value;
        if(current.stage < 14) StateCounts[side][current.stage]++;
    }
}

//整盘初始化棋型状态，遍历所有空点
void InitModelState(){
    memset(StateCells,0,sizeof StateCells);
    memset(StateCounts,0,sizeof StateCounts);
    StateBlackValue = 0;
    for(int side = 0; side < 2; side++){
        for(int row = 1; row <= 15; row++){
            for(int col = 1; col <= 15; col++) StateCells[side][row][col].stage = 14;
        }
    }
    PatternActive = 1;
    for(int row = 1; row <= 15; row++){
        for(int col = 1; col <= 15; col++) RefreshModelPoint(row,col,-1);
    }
    PatternActive = 0;
}

//核实黑棋的成五点，避免把补后成六连的假四当作真实进攻
int BlackFourType(int row, int col, int direction){
    int points = 0;
    //依次试补周围空点，看能形成几个成五点
    for(int i = -4; i <= 4; i++){
        int x = row + i * dx[direction];
        int y = col + i * dy[direction];
        if(i == 0 || GetPiece(x,y) != 0) continue;
        PlacePiece(x,y,1);
        int left = i;
        int right = i;
        while(GetPiece(row + (left - 1) * dx[direction],col + (left - 1) * dy[direction]) == 1) left--;
        while(GetPiece(row + (right + 1) * dx[direction],col + (right + 1) * dy[direction]) == 1) right++;
        if(right - left + 1 >= 5 && left <= 0 && right >= 0 && !ForbidLong(x,y)) points++;
        RemovePiece(x,y);
        if(points >= 2) return ai_open_four;
    }
    if(points == 1) return ai_four;
    return ai_three;
}

// 返回单点棋型分，同时记录攻防排序分与冲四标记。
int AiMoveScore(int row, int col, int player, int forbid){
    if((player != 1 && player != 2) || GetPiece(row,col) != 0) return ai_score_invalid;
    ModelPolicy[player - 1][row][col][0] = 0;
    ModelPolicy[player - 1][row][col][1] = 0;
    ForcingValue[player - 1][row][col] = 0;
    AiInit();
    //禁手预筛：没有两个潜在威胁方向、也没有同线双四可能时，不必递归核实
    int types[4];
    int potential = 0;
    int four_count = 0;
    int possible_win = 0;
    for(int i = 0; i < 4; i++){
        types[i] = PointPattern(row,col,player,i);
        if(types[i] >= ai_open_three) potential++;
        if(types[i] == ai_four) four_count++;
        if(types[i] == ai_open_four) four_count += 2;
        if(types[i] == ai_five) possible_win = 1;
    }
    //普通点直接查棋型；只有成五或黑棋可疑点才试落，走完整规则
    int black_rule = player == 1 && forbid == 1;
    int trial = possible_win || (black_rule && (potential >= 2 || four_count));
    //只有可能成五或禁手可疑时，才真的试落子走完整规则
    if(trial) PlacePiece(row,col,player);
    int won = possible_win && ifsuccess(row,col,player);
    //成五直接返回胜利分，黑棋还要排除长连禁手
    if(won){
        int score = ai_score_win;
        if(black_rule && ForbidLong(row,col)) score = ai_score_invalid;
        RemovePiece(row,col);
        return score;
    }
    //黑棋可能出现三三或四四时，再做完整禁手判断
    if(black_rule && (potential >= 2 || four_count >= 2) && ifforbid(row,col)){
        RemovePiece(row,col);
        return ai_score_invalid;
    }
    //按方向累加棋型分，再加组合棋型分
    const int value[7] = {0,10,100,1000,10000,100000,ai_score_win};
    int score = 0;
    int fours = 0;
    int threes = 0;
    for(int i = 0; i < 4; i++){
        int type = types[i];
        //九格查表看不到更远的黑子，高威胁方向用真实棋盘复核
        if(player == 1 && forbid == 1 && (type == ai_four || type == ai_open_four)) type = BlackFourType(row,col,i);
        score += value[type];
        if(type == ai_four) fours++;
        if(type == ai_open_three) threes++;
    }
    //双四、四三、双三额外加分
    if(fours >= 2) score += 100000;
    else if(fours >= 1 && threes >= 1) score += 50000;
    else if(threes >= 2) score += 20000;
    //同等棋型优先靠近中心
    score += 14 - abs(row - 8) - abs(col - 8);//同等棋型优先中间
    ForcingValue[player - 1][row][col] = fours > 0;
    ModelCell model = PatternActive && forbid == StateRule ? StateCells[player - 1][row][col]
                                                          : ModelValue(row,col,player,forbid);
    ModelPolicy[player - 1][row][col][0] = model.own;
    ModelPolicy[player - 1][row][col][1] = model.defend;
    if(trial) RemovePiece(row,col);
    return score;
}

// 两边都没有成四或双活三可能，直接使用已维护的棋型和排序分。
// 更强的候选仍交给 AiMoveScore 走完整的胜负与禁手检查。
//普通点的快速评分，威胁不大的点直接用维护好的棋型排序
int PlainMove(AiMove *m, int row, int col, int player){
    uint32_t pair = 0;
    for(int d = 0; d < 4; d++){
        int key = (PatternKey[row][col][d] >> 2) & 65535;
        pair += LinePair[key];
    }
    int black = pair & 65535;
    int white = pair >> 16;
    if(black >= 2000 || white >= 2000) return 0;
    int center = 14 - abs(row - 8) - abs(col - 8);
    int order = StateCells[player-1][row][col].own + StateCells[2-player][row][col].defend;
    int own = player == 1 ? black : white;
    int other = player == 1 ? white : black;
    *m = (AiMove){row,col,order * 16 + center,own + center,other + center,0};
    return 1;
}

//列出全部候选：优先邻域内的空点，没有邻域时退回全盘
int CollectMoves(AiMove moves[ai_max_moves], int player, int forbid, int sorted, int all){
    if(moves == NULL || (player != 1 && player != 2)) return 0;
    unsigned local[16] = {0};
    unsigned *nearby = Nearby;
    int stones = SearchStones;
    int cnt = 0;
    if(!PatternActive){
        nearby = local;
        stones = 0;
        for(int row = 1; row <= 15; row++){
            for(int col = 1; col <= 15; col++){
                if(!GetPiece(row,col)) continue;
                stones++;
                unsigned area = (31u << col) >> 2;
                for(int x = row - 2; x <= row + 2; x++){
                    if(x >= 1 && x <= 15) nearby[x] |= area & 0xfffeu;
                }
            }
        }
    }
    //空棋盘时直接走天元
    if(stones == 0){
        moves[0].row = 8;
        moves[0].col = 8;
        moves[0].attack = AiMoveScore(8,8,player,forbid);
        moves[0].defend = 0;
        moves[0].forcing = 0;
        moves[0].score = moves[0].attack;
        return 1;
    }
    //第一遍只看邻域；邻域内没有合法点时才扫全盘
    for(int pass = 0; pass < 2 && cnt == 0; pass++){
        for(int row = 1; row <= 15; row++){
            // 确认对手有杀路后，第一次复查允许全盘试防。
            unsigned bits = pass || all ? 0xfffeu : nearby[row];
            while(bits){
                int col = TakeColumn(&bits);
                if(GetPiece(row,col)) continue;
                //普通点用缓存棋型直接算排序分，威胁大的点再走完整评分
                if(PatternActive && forbid == StateRule && PlainMove(&moves[cnt],row,col,player)){
                    cnt++;
                    continue;
                }
                int attack = AiMoveScore(row,col,player,forbid);
                if(attack == ai_score_invalid) continue;
                int defend = AiMoveScore(row,col,3 - player,forbid);
                if(defend == ai_score_invalid) defend = 0;//对方走这里会被判禁手，不算防守价值
                moves[cnt].row = row;
                moves[cnt].col = col;
                moves[cnt].attack = attack;
                moves[cnt].defend = defend;
                moves[cnt].forcing = ForcingValue[player - 1][row][col] | (ForcingValue[2 - player][row][col] << 1);
                if(attack == ai_score_win) moves[cnt].score = 3000000 + attack;
                else if(defend == ai_score_win) moves[cnt].score = 2000000 + attack;
                else{
                    int model = ModelPolicy[player - 1][row][col][0] + ModelPolicy[2 - player][row][col][1];
                    moves[cnt].score = model * 16 + 14 - abs(row - 8) - abs(col - 8);
                }
                cnt++;
            }
        }
    }
    //插入排序；同分保持行列顺序，结果可重复
    if(!sorted) return cnt;
    for(int i = 1; i < cnt; i++){
        AiMove current = moves[i];
        int j = i;
        while(j > 0 && moves[j - 1].score < current.score){
            moves[j] = moves[j - 1];
            j--;
        }
        moves[j] = current;
    }
    return cnt;
}

int AiGenerateMoves(AiMove moves[ai_max_moves], int player, int forbid){
    return CollectMoves(moves,player,forbid,1,0);
}//对外生成候选走法

//获取当前时间（秒），Windows下用高精度计时器
double AiNow(){
#ifdef _WIN32
    LARGE_INTEGER frequency;
    LARGE_INTEGER counter;
    QueryPerformanceFrequency(&frequency);
    QueryPerformanceCounter(&counter);
    return (double)counter.QuadPart / (double)frequency.QuadPart;
#else
    return (double)clock() / CLOCKS_PER_SEC;
#endif
}

//置换表存分时要按层数修正胜负分
int HashScore(int score, int ply){
    if(score > ai_mate - 1000) return score + ply;
    if(score < -ai_mate + 1000) return score - ply;
    return score;
}

// 只奖励最强的一类威胁，避免重复计算同一条线的多个进攻点。
int InitiativeBase(const int count[]){
    if(count[13]) return 5000;
    if(count[12]) return 2600;
    if(count[11]) return 1000;
    if(count[8]) return 650;
    if(count[10]) return 240;
    if(count[7]) return 145;
    if(count[9]) return 85;
    if(count[6]) return 65;
    if(count[5]) return 30;
    return count[4] ? 12 : 0;
}
//局面主动权的简化评估，当前只取最强的一类棋型
int Initiative(const int count[]){
    return InitiativeBase(count);
}

// 离线训练的16隐层ReLU评估网络：输入为27维局面特征，训练数据来自本项目自有对局。

//网络输入均值、标准差和两层权重
const double MlpMean[27] = {-257.5424802, 22.24925242, 11.73649956, 3.383465259, 4.557255937, 3.434300792, 2.137554969, 0.07950747581, 2.33526825, 1.079507476, 0.108003518, 0.2240985048, 0.036235708, 22.71961302, 12.0823219, 3.688302551, 4.904837291, 3.697801231, 2.46824978, 0.1032541777, 2.502902375, 1.250131926, 0.1516270888, 0.4890061566, 0.3222515391, 759.0816183, 2288.676869};
const double MlpStd[27] = {347.5465684, 7.959415629, 5.701228499, 2.838113689, 2.948476141, 2.626591283, 2.015264179, 0.3291904253, 2.07514837, 1.248116443, 0.3478001832, 0.5943886692, 0.1924408985, 7.910327053, 5.655882024, 3.008568009, 3.048234836, 2.68002883, 2.125090679, 0.3821868744, 2.070490495, 1.321249935, 0.4060443606, 0.796933755, 0.5347444799, 1170.438096, 1974.604248};
//16个隐藏单元的第一层权重
const double MlpW1[16][27] = {
    {-0.1885602784, 0.0531863983, -0.09194445978, 0.1774486915, -0.1348910541, 0.1010299959, -0.1381139872, 0.03872099529, -0.03615709751, -0.1976169879, -0.1681279117, -0.1382048511, -0.01793618545, -0.101426391, -0.06164742757, -0.02701190319, -0.1843352159, -0.05196159141, 0.1161085373, -0.06862574347, -0.03987354047, 0.0273685343, 0.02113933928, 0.05304135468, -0.08029292853, -0.170495052, 0.01350752936},
    {0.1910491437, -0.02695251527, -0.01884764609, -0.04107055098, -0.1362906303, -0.06378253936, 0.09612789949, -0.1048185642, -0.1380532463, -0.07824409102, -0.01154994459, 0.06881353204, 0.02602171492, 0.03764473593, -0.05885685313, 0.06178030111, -0.1143008201, -0.02288774405, -0.1373768833, 0.08363917187, 0.056711973, -0.1443538755, -0.07622862664, -0.146183341, -0.02490549084, 0.07443277752, -0.03421820562},
    {-0.06150895847, -0.1425440763, -0.1806725629, -0.1155218151, -0.1484288255, 0.01893311512, 0.0837534538, 0.008391789993, 0.1526253826, 0.2232235911, 0.1831461018, 0.09570346707, 0.1409812183, 0.02532916053, -0.04479980926, 0.1495356529, 0.06197024504, 0.1638635127, 0.28914188, 0.1562638326, -0.2045602442, -0.04573277032, 0.1259521414, 0.1501560876, -0.09426083237, 0.3287730512, 0.02763793494},
    {-0.133288757, -0.007859849491, -0.04089695289, 0.03404733484, -0.05188400219, 0.0009385767799, -0.08228553504, -0.002602369218, -0.008956360608, -0.1208255192, -0.1015974908, -0.05978569146, -0.01628789727, 0.01712214613, -0.004499625758, 0.01593500423, 0.00633991496, -0.06727394833, 0.001633702571, -0.04517029908, -0.0003003549902, -0.003418696044, -0.001200774085, -0.008485607361, -0.05598772101, -0.080940795, -0.03474842837},
    {0.2309177795, 0.05925036146, 0.1429182112, 0.004709740284, 0.1381021934, 0.04798254041, -0.01741982963, 0.0290174015, 0.2962027675, 0.2414540076, 0.003603154504, -0.1212438264, 0.1203957181, 0.07177472276, 0.02283312502, 0.1193350511, 0.1132364543, -0.00540881823, 0.249752392, -0.1982659082, -0.09580540106, 0.09064860675, 0.01813893234, 0.03836130887, -0.03761882229, 0.08405233908, 0.05415170502},
    {0.4337502452, 0.05404560115, -0.01427524881, 0.03219903155, 0.02001939003, -0.1714783085, 0.01174998365, -0.104644841, -0.06747212371, -0.07321840168, 0.01228489998, -0.04845690399, 0.07737934423, 0.06441683473, -0.08031528531, 0.08640617463, -0.08636513402, -0.0361554298, -0.1768292177, -0.06052447157, 0.01330778113, -0.2389213812, -0.1950400021, -0.1727040524, -0.03141685231, 0.02425725357, 0.04504750315},
    {-0.2162349646, 0.05181062785, -0.07072598321, -0.07186810983, -0.2017548787, -0.1455299541, -0.2599459577, 0.07104460242, 0.1924046085, -0.09134125273, -0.0587674534, -0.08193279687, -0.0147207914, 0.09967688174, 0.1196336228, -0.04574306262, 0.05213597085, -0.1475377106, 0.05951137072, -0.01148366069, 0.02200040268, -0.02422501621, -0.06857333137, -0.09690551366, -0.08368775428, -0.08091066146, -0.1225059781},
    {-0.2390938346, 0.02210233026, 0.01516264392, 0.1459099785, 0.1022624436, 0.1392140747, 0.2846510603, 0.09833709828, -0.08491662207, -0.02251432815, 0.04861614448, 0.164086917, -0.1156322993, -0.1177331435, -0.133385402, 0.0072472875, -0.02963043006, 0.06133472975, 0.1197558591, -0.08437397273, 0.2291084869, 0.3350937494, 0.1032888204, 0.09255039804, 0.207552357, -0.01706825777, 0.1600401166},
    {-0.07385727708, -0.008332903841, 0.09512666399, -0.004814937338, 0.1026590741, -0.01536715957, 0.0784003625, 0.02746125595, -0.07740192783, 0.02345066903, 0.1192281174, 0.1602808071, -0.06156314655, -0.03636022232, 0.02688450423, -0.04217846512, 0.008469649311, 0.02051199918, 0.02010441744, -0.006394373214, 0.01162552654, 0.01304804418, 0.02436565694, -0.01419711855, 0.2574068221, 0.09149159932, 0.09879630402},
    {-0.3933860278, -0.09367749645, 0.06241657782, -0.1200905208, 0.06364909589, -0.2821547365, -0.2469092332, -0.07384330493, 0.1843832028, -0.1226239431, -0.1670484401, -0.08386194848, -0.06765689224, 0.09707384923, 0.02829178943, 0.1364316728, 0.1574211111, 0.04719250412, 0.03690151917, -0.1476956527, -0.00806042292, 0.009542345916, 0.03138999824, -0.116769868, -0.1165949842, -0.1618731052, -0.09886617649},
    {0.1829197685, 0.03980091003, 0.1115367226, 0.0001874089465, -0.00718003191, -0.03047172924, 0.04160494077, -0.01492560364, 0.06248377485, 0.05983682142, 0.08671496511, 0.04921867339, 0.09474352872, 0.05111586918, 0.007921660239, 0.09502215009, 0.01313844059, 0.006061918285, 0.1441380919, -0.05535821556, -0.03877634185, 0.03729532757, 0.055303345, 0.1356600797, -0.1962372668, 0.251175348, -0.1593784017},
    {-0.09779967757, 0.04180929645, 0.05542044363, 0.1191919229, 0.1788578974, 0.1522470986, 0.1909481028, 0.09349877273, -0.3620654648, -0.09395924848, 0.08839592692, 0.2743333023, -0.1064780327, -0.04307594903, -0.1315782166, -0.0345940162, -0.158917028, -0.04237609954, 0.1889811312, -0.01189484286, 0.003808431316, 0.05261002916, 0.07796287577, 0.1044640365, 0.3227669615, 0.04398572802, 0.1441040858},
    {0.3629038406, 0.1757874952, 0.0661145192, -0.05914346983, 0.2195922386, -0.01917618563, -0.1061024052, -0.08937195734, 0.1656490452, 0.05570452435, -0.06060597915, -0.09998959742, 0.06285782921, -0.1213930791, -0.03515587281, -0.1424298843, -0.1086986568, -0.2838965021, 0.03242616981, -0.02600836589, 0.2919443082, -0.1577612689, -0.0881493084, -0.0516524081, 0.0420343108, -0.1170627347, 0.2457185163},
    {-0.3366482419, 0.0943490152, -0.04055330465, 0.03431830656, 0.02885385167, -0.09449534551, 0.2350776798, -0.1233713778, -0.0078058184, 0.01738761161, 0.02667240159, 0.07574154077, -0.1021504347, 0.1842312406, 0.1417206087, -0.08827402514, 0.2111507969, 0.01004919041, -0.0589477156, -0.01839265581, 0.2862125669, 0.1408584547, -0.04021241048, -0.08253887728, 0.1956589064, -0.005357595678, -0.02770435686},
    {-0.02767125548, -0.1015336017, -0.1654381856, 0.005668826027, 0.09251861722, 0.1227571629, 0.04766532573, -0.006422553479, 0.03198418379, 0.1467697178, 0.03860667157, -0.03225165717, 0.1154981229, -0.0668526952, 0.1336175321, 0.04195424042, 0.1553684275, 0.1409099885, 0.2566572159, -0.01990319061, -0.2054993689, 0.04879020273, 0.0136372961, 0.2034154803, -0.1626005736, 0.2069450511, -0.140001678},
    {-2.009823491e-27, 4.555023406e-28, -4.167092903e-29, -4.071923384e-28, -1.652952731e-28, 3.702764997e-28, -9.271278412e-29, 2.372360036e-29, 6.795234062e-29, -3.0683769e-29, -3.546376511e-28, -1.564653289e-28, -1.983695067e-28, -5.199635191e-28, -1.182606064e-28, 2.185293249e-28, -3.271988737e-28, -2.145677305e-28, -5.924726867e-28, -4.399134843e-28, 1.148559333e-28, 1.879507742e-28, 3.314023898e-28, -6.502615785e-28, 1.172931548e-28, -3.510661425e-28, -3.525622933e-28},
};
const double MlpB1[16] = {0.3367654072, 0.1281145878, -0.1491620314, 0.3400782464, 0.409590662, 0.8379298828, 0.1053804579, 0.5080277304, -0.3335464215, 0.8009552074, 0.1265772619, -0.3604286765, 0.1794564583, 0.2204321318, -0.09314112055, -0.3151314158};
const double MlpW2[16] = {-0.5714694404, 0.4665068575, 0.7714988028, -0.276264483, 0.6618634245, 0.6618204479, -0.5873768009, -0.7467846164, -0.4118595579, -0.7491529166, 0.5124837856, -0.7665829598, 0.7810232772, -0.6932664055, 0.6392886148, 2.012655411e-27};
const double MlpB2 = 0.5347594096;

//用训练好的小神经网络评估当前局面
int PositionScore(int player, int){
    int sign = player == 1 ? 1 : -1;
    //把棋型统计转成27维特征
    double f[27];
    f[0] = (double)StateBlackValue * sign;
    for(int i = 0; i < 12; i++){
        f[1 + i] = (double)StateCounts[player - 1][i + 2];
        f[13 + i] = (double)StateCounts[2 - player][i + 2];
    }
    f[25] = (double)Initiative(StateCounts[player - 1]);
    f[26] = (double)Initiative(StateCounts[2 - player]);
    //特征标准化
    double x[27];
    for(int i = 0; i < 27; i++){
        x[i] = (f[i] - MlpMean[i]) / MlpStd[i];
    }
    //两层全连接，隐层用ReLU
    double out = MlpB2;
    for(int j = 0; j < 16; j++){
        double s = MlpB1[j];
        for(int i = 0; i < 27; i++){
            s += MlpW1[j][i] * x[i];
        }
        out += MlpW2[j] * (s > 0.0 ? s : 0.0);
    }
    //限制输出范围，防止分数过大
    if(out > 30.0) out = 30.0;
    if(out < -30.0) out = -30.0;
    int value = (int)(out * 1200.0);
    if(value > 6000) value = 6000;
    if(value < -6000) value = -6000;
    return value;
}

//根节点准备：与 Search 的 ply==0 初始化保持一致
void PrepareRoot(int player, int forbid){
    AiInit();
    StateRule = forbid;
    InitPatterns();
    PositionKey = ((uint64_t)player << 62) ^ ((uint64_t)forbid << 60);
    for(int row = 1; row <= 15; row++){
        for(int col = 1; col <= 15; col++){
            int stone = GetPiece(row,col);
            if(stone) PositionKey ^= HashStone[stone - 1][row * 16 + col];
        }
    }
}


//搜索中共用的截止时间、节点数和停止标志
typedef struct {
    double deadline;
    unsigned long nodes;
    int stopped;
    int forbid;
} AiSearch;

//时间到了就标记停止，让上层尽快退出
int TimeUp(AiSearch *search){
    if(AiNow() >= search->deadline) search->stopped = 1;
    return search->stopped;
}

// 有界威胁空间搜索。只把完整的杀路视为胜，超时或缓存冲突一律保守返回。
unsigned ThreatPath[16];
unsigned Refuted[16];
unsigned Defenses[16];

//威胁走法排序：先比总分，再比进攻分，最后按行列稳定排序
int BetterThreatMove(AiMove a, AiMove b){
    if(a.score != b.score) return a.score > b.score;
    if(a.attack != b.attack) return a.attack > b.attack;
    if(a.row != b.row) return a.row < b.row;
    return a.col < b.col;
}
//插入排序，保证相同分数时顺序稳定
void SortThreatMoves(AiMove moves[], int count){
    for(int i = 1; i < count; i++){
        AiMove current = moves[i];
        int j = i;
        while(j > 0 && BetterThreatMove(current, moves[j - 1])){
            moves[j] = moves[j - 1];
            j--;
        }
        moves[j] = current;
    }
}

//威胁搜索中临时落子或撤子，同时更新Zobrist键
void ThreatStone(int row, int col, int side){
    int stone = side ? side : GetPiece(row, col);
    PositionKey ^= HashStone[stone - 1][row * 16 + col];
    if(side) PlacePiece(row, col, side);
    else RemovePiece(row, col);
    if(PatternActive){
        UpdatePatterns(row, col, side);
        PatternActive = 1;
    }
}

// 只生成能延续进攻的点；黑棋禁手、长连和假四交给完整规则复核。
int ThreatMoves(AiMove moves[], int side, int forbid, int level){
    int count = 0;
    if(level == ai_five && PatternActive && !StateCounts[side - 1][13]) return 0;
    for(int r = 1; r <= 15; r++){
        unsigned bits = PatternActive ? Nearby[r] : 0xfffeu;
        if(PatternActive && level >= ai_four){
            bits = level == ai_five ? Tactical[side - 1][r] : Pressure[side - 1][r];
        }
        while(bits){
            int c = TakeColumn(&bits);
            if(GetPiece(r, c)) continue;
            int d = 0;
            while(d < 4 && PointPattern(r, c, side, d) < level) d++;
            if(d == 4) continue;
            int value = AiMoveScore(r, c, side, forbid);
            if(value < (level == ai_open_three ? 1000 : 10000)) continue;
            moves[count++] = (AiMove){r, c, value, value, 0, 0};
        }
    }
    SortThreatMoves(moves, count);
    return count;
}

// 只缓存完整搜索后没有找到杀法的局面；超时绝不写入缓存。
//失败缓存：只记录完整搜索后确认没有杀法的局面
typedef struct {
    uint64_t key;
    int budget;
} ThreatMiss;
ThreatMiss ThreatTable[65536];
int LinkedSearch;

int FindThreat(AiSearch *search, int side, int left, int threes,
                      AiMove *first, const unsigned char parent[]);

//尝试对方所有应手，只要有一种能破坏进攻就返回失败
int AllRepliesLose(AiSearch *search, int side, int left, int threes, const unsigned char layer[]){
    int other = 3 - side, forbid = search->forbid;
    AiMove attack[ai_max_moves], reply[ai_max_moves];
    if(ThreatMoves(reply, other, forbid, ai_five)) return 0;
    int count = ThreatMoves(attack, side, forbid, ai_five);
    if(count){
        AiMove gain = attack[0];
        ThreatPath[gain.row] |= 1u << gain.col;
        if(count > 1 && attack[1].attack == ai_score_win){
            ThreatPath[attack[1].row] |= 1u << attack[1].col;
            return 1;
        }
        if(AiMoveScore(gain.row, gain.col, other, forbid) == ai_score_invalid) return 1;
        ThreatStone(gain.row, gain.col, other);
        int win = FindThreat(search, side, left, threes, NULL, layer);
        ThreatStone(gain.row, gain.col, 0);
        return win;
    }
    if(!threes || left <= 0 || TimeUp(search)) return 0;
    count = ThreatMoves(attack, side, forbid, ai_four);
    if(!count || attack[0].attack < 100000) return 0;
    AiMove gain = attack[0];
    int replies = ThreatMoves(reply, other, forbid, ai_four);
    ThreatStone(gain.row, gain.col, side);
    count = ThreatMoves(attack, side, forbid, ai_five);
    ThreatStone(gain.row, gain.col, 0);
    if(count < 2) return 0;
    unsigned cost[16] = {0};
    cost[gain.row] = 1u << gain.col;
    for(int i = 0; i < 2; i++) cost[attack[i].row] |= 1u << attack[i].col;
    for(int r = 1; r <= 15; r++) ThreatPath[r] |= cost[r];
    for(int i = 0; i < replies; i++) cost[reply[i].row] |= 1u << reply[i].col;
    // 挡进攻点、占成五点、异地冲四都可能推翻这条杀路。
    int distant = side == 1 && forbid == 1;
    for(int pass = 0; pass <= distant; pass++){
        for(int r = 1; r <= 15; r++){
            if(TimeUp(search)) return 0;
            unsigned bits = pass ? (0xfffeu & ~cost[r]) : cost[r];
            while(bits){
                int c = TakeColumn(&bits);
                if(GetPiece(r, c)) continue;
                if(pass){
                    int active = PatternActive;
                    PatternActive = 0;
                    PlacePiece(r, c, other);
                    int score = AiMoveScore(gain.row, gain.col, side, forbid);
                    RemovePiece(r, c);
                    PatternActive = active;
                    if(score >= 100000) continue;
                }
                if(AiMoveScore(r, c, other, forbid) == ai_score_invalid) continue;
                ThreatStone(r, c, other);
                int win = FindThreat(search, side, left, threes - 1, NULL, layer);
                ThreatStone(r, c, 0);
                if(!win) return 0;
            }
        }
    }
    return !TimeUp(search);
}

//威胁空间搜索主函数，left是还能连续冲四的次数，threes是允许的活三数量
int FindThreat(AiSearch *search, int side, int left, int threes,
                      AiMove *first, const unsigned char parent[]){
    if(left <= 0 || TimeUp(search)) return 0;
    int budget = ((left * 32 + threes) * 4 + side) * 4 + search->forbid;
    if(LinkedSearch) budget += 65536;
    unsigned index = (unsigned)(PositionKey ^ (PositionKey >> 32) ^ (budget * 251u));
    ThreatMiss *entry = &ThreatTable[index & 65535];
    if(PatternActive && entry->key == PositionKey && entry->budget == budget) return 0;
    search->nodes++;
    AiMove moves[ai_max_moves];
    int count = ThreatMoves(moves, side, search->forbid, threes ? ai_open_three : ai_four);
    // 对手能立即成五时，己方进攻必须同时封住该点。
    if(count && moves[0].attack != ai_score_win && PatternActive &&
       StateCounts[2 - side][13]){
        AiMove reply[ai_max_moves];
        int wins = ThreatMoves(reply, 3 - side, search->forbid, ai_five);
        if(wins){
            int n = 0;
            for(int i = 0; i < count && wins == 1; i++){
                if(moves[i].row == reply[0].row && moves[i].col == reply[0].col)
                    moves[n++] = moves[i];
            }
            count = n;
        }
    }
    // 比较连续两轮威胁：新活三、由三升四、四三与应冲点优先。
    unsigned char layer[256] = {0};
    int keep = 0;
    for(int i = 0; i < count; i++){
        AiMove m = moves[i];
        int pos = m.row * 16 + m.col;
        int grade = m.attack >= 100000 ? 3 : ForcingValue[side - 1][m.row][m.col] ? 2 : 1;
        layer[pos] = (unsigned char)grade;
        if(parent && grade > parent[pos]) m.score += 5000;
        else if(LinkedSearch && parent && m.attack < 50000 && !StateCounts[2 - side][13]) continue;
        if(LinkedSearch && grade == 1 && StateCells[side - 1][m.row][m.col].stage >= 7)
            m.score += 16000;
        moves[keep++] = m;
    }
    count = keep;
    if(parent || LinkedSearch) SortThreatMoves(moves, count);
    if(LinkedSearch && parent && count > 2) count = 2;
    unsigned previous[16];
    memcpy(previous, ThreatPath, sizeof previous);
    for(int i = 0; i < count; i++){
        if(TimeUp(search)) return 0;
        AiMove m = moves[i];
        ThreatStone(m.row, m.col, side);
        int win = m.attack == ai_score_win || AllRepliesLose(search, side, left - 1, threes, layer);
        ThreatStone(m.row, m.col, 0);
        if(win && !TimeUp(search)){
            ThreatPath[m.row] |= 1u << m.col;
            if(first) *first = m;
            return 1;
        }
        memcpy(ThreatPath, previous, sizeof previous);
    }
    if(PatternActive && !TimeUp(search)) *entry = (ThreatMiss){PositionKey, budget};
    return 0;
}

//从当前局面开始找必胜威胁路线
int ThreatWin(AiSearch *search, int side, int left, int threes, AiMove *first){
    return FindThreat(search, side, left, threes, first, NULL);
}

//长路线威胁搜索，允许连续冲四并配合活三
int LongAttack(AiSearch *search, int side, AiMove *first){
    if(TimeUp(search)) return 0;
    LinkedSearch = 1;
    int win = ThreatWin(search, side, 14, 5, first);
    LinkedSearch = 0;
    return win;
}

// 根着防守：先探测对方连冲/带活三杀路，再逐手排除不能防守的根候选。
// 超时只保留不确定结果，不把不确定当成安全或失败。
int CheckDefense(AiSearch *search, int side, AiMove moves[], int count, double end){
    AiMove start = {0};
    memset(ThreatPath, 0, sizeof ThreatPath);
    search->stopped = 0;
    double probe = search->deadline;
    search->deadline = (AiNow() + probe) / 2;
    //先探测对方能不能直接连续冲四获胜
    int vcf = ThreatWin(search, 3 - side, 11, 0, &start);
    search->deadline = probe;
    search->stopped = 0;
    if(!vcf && !ThreatWin(search, 3 - side, 6, 2, &start)) return count;
    count = CollectMoves(moves, side, search->forbid, 0, 1);
    for(int i = 0; i < count; i++){
        AiMove *m = &moves[i];
        if(ThreatPath[m->row] & (1u << m->col)) m->score += 1000000;
        if(m->attack >= 10000) m->score += 1500000;
        if(m->row == start.row && m->col == start.col) m->score += 2000000;
    }
    SortThreatMoves(moves, count);
    double share = (end - AiNow()) / 6;
    //逐个根候选试防，排除仍然会输的着法
    for(int i = 0; i < count && AiNow() < end; i++){
        AiMove m = moves[i];
        search->stopped = 0;
        search->deadline = AiNow() + share;
        if(search->deadline > end) search->deadline = end;
        ThreatStone(m.row, m.col, side);
        int loses = ThreatWin(search, 3 - side, vcf ? 11 : 6, vcf ? 0 : 2, NULL);
        if(!loses && !search->stopped){
            loses = ThreatWin(search, 3 - side, vcf ? 6 : 11, vcf ? 2 : 0, NULL);
        }
        ThreatStone(m.row, m.col, 0);
        if(loses) Refuted[m.row] |= 1u << m.col;
        else if(!search->stopped) Defenses[m.row] |= 1u << m.col;
    }
    return count;
}

//写入置换表，bound=1为精确值，2为上界，3为下界
void SaveHash(uint64_t key, int depth, int ply, int score, int bound, AiMove move){
    HashEntry *entry = &HashTable[key & ai_hash_mask];
    entry->key = key;
    entry->score = HashScore(score,ply);
    entry->depth = (short)(depth < -2 ? -2 : depth);
    entry->bound = (unsigned char)bound;
    entry->move = (unsigned char)((move.row - 1) * 15 + move.col - 1);
}

//常规alpha-beta搜索，带置换表和主变例搜索窗口
int Search(AiSearch *search, int player, int depth, int ply, int alpha, int beta){
    search->nodes++;
    if(TimeUp(search)) return 0;
    if(StateCounts[player-1][13]) return ai_mate - ply - 1;
    if(StateCounts[2-player][13] >= 2) return -ai_mate + ply + 2;
    if(depth <= 0){
        int value = PositionScore(player,ply);
        // 末层只对已有四的进攻方补做有限 VCF，避免每个安静叶节点都付出搜索代价。
        if(ply + 2 <= ai_max_ply &&
           (StateCounts[player-1][11] || StateCounts[player-1][12])){
            PatternActive = 1;
            AiMove attack = {0};
            int win = ThreatWin(search,player,8,0,&attack);
            PatternActive = 0;
            if(win && !search->stopped) return ai_mate - ply - 8;
        }
        return value;
    }

    uint64_t key = PositionKey;
    HashEntry *slot = &HashTable[key & ai_hash_mask];
    int hash_move = -1;
    //查置换表，深度够就直接返回缓存
    if(slot->key == key && slot->bound){
        int score = slot->score;
        if(score > ai_mate - 1000) score -= ply;
        else if(score < -ai_mate + 1000) score += ply;
        if(slot->depth >= depth){
            if(slot->bound == 1) return score;
            if(slot->bound == 2 && score <= alpha) return score;
            if(slot->bound == 3 && score >= beta) return score;
        }
        hash_move = slot->move;
    }

    AiMove moves[ai_max_moves];
    PatternActive = 1;
    int count = CollectMoves(moves,player,search->forbid,1,0);
    PatternActive = 0;
    if(count == 0) return SearchStones == 225 ? 0 : -ai_mate + ply;
    if(moves[0].attack == ai_score_win) return ai_mate - ply - 1;

    int blocks = 0;
    for(int i = 0; i < count; i++){
        if(moves[i].defend == ai_score_win) moves[blocks++] = moves[i];
    }
    //对手有成五威胁时，只留下能直接挡住的点
    if(blocks) count = blocks;
    else if(StateCounts[2-player][13]) return -ai_mate + ply + 2;

    //置换表给出的最佳走法优先搜索
    if(hash_move >= 0){
        for(int i = 0; i < count; i++){
            if((moves[i].row - 1) * 15 + moves[i].col - 1 == hash_move){
                AiMove t = moves[0]; moves[0] = moves[i]; moves[i] = t;
                break;
            }
        }
    }
    //限制内部节点分支宽度
    if(count > ai_search_width) count = ai_search_width;

    int original_alpha = alpha;
    int best = -ai_infinity;
    AiMove best_move = moves[0];
    for(int i = 0; i < count; i++){
        AiMove m = moves[i];
        uint64_t state_key = PositionKey;
        PlacePiece(m.row,m.col,player);
        UpdatePatterns(m.row,m.col,player);
        PositionKey = state_key ^ HashStone[player-1][m.row*16+m.col] ^ (UINT64_C(3) << 62);
        int score;
        //第一个走法用完整窗口，其余走法先用零窗口试探
        if(i == 0)
            score = -Search(search,3-player,depth-1,ply+1,-beta,-alpha);
        else{
            score = -Search(search,3-player,depth-1,ply+1,-alpha-1,-alpha);
            if(score > alpha && score < beta)
                score = -Search(search,3-player,depth-1,ply+1,-beta,-alpha);
        }
        RemovePiece(m.row,m.col);
        UpdatePatterns(m.row,m.col,0);
        PositionKey = state_key;
        if(search->stopped) return 0;
        if(score > best){
            best = score;
            best_move = m;
        }
        if(score > alpha) alpha = score;
        if(alpha >= beta) break;
    }
    int bound = best <= original_alpha ? 2 : (best >= beta ? 3 : 1);
    SaveHash(key,depth,ply,best,bound,best_move);
    return best;
}

//根节点思考：先做威胁搜索，再做迭代加深
int Think(int player, int forbid, double seconds, AiResult *result){
    if(!result || (player != 1 && player != 2) || (forbid != 1 && forbid != 2) || seconds <= 0) return 0;
    *result = (AiResult){0};
    double start = AiNow();
    PrepareRoot(player,forbid);
    AiMove moves[ai_max_moves];
    PatternActive = 1;
    int count = CollectMoves(moves,player,forbid,1,0);
    PatternActive = 0;
    if(count <= 0) return 0;
    if(moves[0].attack == ai_score_win){
        result->row = moves[0].row;
        result->col = moves[0].col;
        result->score = moves[0].attack;
        result->seconds = AiNow() - start;
        return 1;
    }
    int blocks = 0;
    for(int i = 0; i < count; i++){
        if(moves[i].defend == ai_score_win) moves[blocks++] = moves[i];
    }
    if(blocks) count = blocks;
    int direct = blocks > 0;
    unsigned long tss_nodes = 0;
    //不是必须挡的时候，先花一点时间做有界威胁搜索
    if(!direct && count > 1 && seconds >= 0.10){
        memset(ThreatPath,0,sizeof ThreatPath);
        memset(Refuted,0,sizeof Refuted);
        memset(Defenses,0,sizeof Defenses);
        LinkedSearch = 0;
        AiSearch tss = {start + seconds * 0.07,0,0,forbid};
        AiMove win_move = {0};
        PatternActive = 1;
        //依次尝试直接VCF、长路线威胁和VCT，最后检查防守
        int found = ThreatWin(&tss,player,11,0,&win_move);
        if(!found){
            tss.stopped = 0;
            tss.deadline = start + seconds * 0.12;
            found = LongAttack(&tss,player,&win_move);
            if(!found){
                tss.stopped = 0;
                tss.deadline = start + seconds * 0.22;
                found = ThreatWin(&tss,player,7,3,&win_move);
            }
        }
        if(!found){
            tss.stopped = 0;
            tss.deadline = start + seconds * 0.30;
            count = CheckDefense(&tss,player,moves,count,start + seconds * 0.45);
            // 让根节点真正使用防守探测结果：先排除已知会输的着法，
            // 再把确认可防的点提前，避免它们被根宽度裁掉。
            int kept = 0;
            for(int i = 0; i < count; i++){
                AiMove m = moves[i];
                unsigned bit = 1u << m.col;
                if(Refuted[m.row] & bit) continue;
                if(Defenses[m.row] & bit) m.score += 500000;
                moves[kept++] = m;
            }
            if(kept > 0) count = kept;
            SortThreatMoves(moves,count);
        }
        tss_nodes = tss.nodes;
        PatternActive = 0;
        if(found){
            result->row = win_move.row;
            result->col = win_move.col;
            result->score = ai_mate;
            result->depth = 0;
            result->nodes = tss.nodes;
            result->seconds = AiNow() - start;
            return 1;
        }
    }
    //根节点限制候选数，防止太慢
    if(count > ai_root_width) count = ai_root_width;
    if(count == 1){
        result->row = moves[0].row;
        result->col = moves[0].col;
        result->score = moves[0].score;
        result->seconds = AiNow() - start;
        return 1;
    }

    memset(HashTable,0,sizeof HashTable);
    AiSearch search = {start + seconds,0,0,forbid};
    AiMove best = moves[0];
    int best_score = 0;
    int completed_depth = 0;

    //从浅到深迭代加深，超时就返回上一层结果
    int max_depth = ai_max_depth;
    for(int depth = 1; depth <= max_depth; depth++){
        if(completed_depth > 0){
            for(int i = 0; i < count; i++){
                if(moves[i].row == best.row && moves[i].col == best.col){
                    AiMove t = moves[0]; moves[0] = moves[i]; moves[i] = t;
                    break;
                }
            }
        }
        int alpha = -ai_infinity;
        int beta = ai_infinity;
        int iter_score = -ai_infinity;
        AiMove iter_move = moves[0];
        for(int i = 0; i < count; i++){
            AiMove m = moves[i];
            uint64_t state_key = PositionKey;
            PlacePiece(m.row,m.col,player);
            UpdatePatterns(m.row,m.col,player);
            PositionKey = state_key ^ HashStone[player-1][m.row*16+m.col] ^ (UINT64_C(3) << 62);
            int score = -Search(&search,3-player,depth-1,1,-beta,-alpha);
            RemovePiece(m.row,m.col);
            UpdatePatterns(m.row,m.col,0);
            PositionKey = state_key;
            if(search.stopped) break;
            if(score > iter_score){
                iter_score = score;
                iter_move = m;
            }
            if(score > alpha) alpha = score;
        }
        if(search.stopped) break;
        best = iter_move;
        best_score = iter_score;
        completed_depth = depth;
        if(best_score >= ai_mate - 1000) break;
        if(AiNow() >= search.deadline) break;
    }

    result->row = best.row;
    result->col = best.col;
    result->score = best_score;
    result->depth = completed_depth;
    result->nodes = search.nodes + tss_nodes;
    result->seconds = AiNow() - start;
    return 1;
}

//对外AI思考接口
int AiThink(int player, int forbid, double seconds, AiResult *result){
    return Think(player,forbid,seconds,result);
}

//当前版本没有并行搜索，直接调用普通思考
int AiParallelThink(int player, int forbid, double seconds, AiResult *result){
    return AiThink(player,forbid,seconds,result);
}


