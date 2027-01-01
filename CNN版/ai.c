
#include "ai.h"
#include "board.h"
#include "game.h"
#include <stdlib.h>
#include <stdio.h>
#include <string.h>
#include <time.h>
#include <stdint.h>
#ifdef _WIN32
#include <windows.h>
#endif
#include "policy_cnn.h"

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
// 由本项目完整搜索版自对弈数据训练，替换原神经网络评估头文件。
// 依赖包含处已声明的 StateBlackValue / StateCounts。
static int InitiativeBase(const int count[]){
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
static int Initiative(const int count[]){
    return InitiativeBase(count);
}

#define NN_H 32
static const double MlpMean[27] = {-96.0455759023, 21.8433269466, 11.0909633445, 3.56010302478, 4.52074630147, 3.11533750039, 1.97886107359, 0.0772371768697, 2.35735150925, 1.12538869868, 0.101925432673, 0.20064704589, 0.0375035336244, 22.3450702013, 11.4250400477, 3.91641800421, 4.91029305525, 3.38423846468, 2.31834029588, 0.100009422998, 2.50259132456, 1.28262713195, 0.151490404247, 0.483399817822, 0.291359110469, 740.82165405, 2128.15061092};
static const double MlpStd[27] = {209.07080476, 8.04680632068, 5.28698514247, 3.11703956288, 3.05101861858, 2.51199016042, 1.9248595912, 0.318078465627, 2.23737685608, 1.34038590195, 0.34339632258, 0.565030584887, 0.190487476119, 8.00864301067, 5.26396051814, 3.30110229867, 3.1737776876, 2.57071126806, 2.06317764266, 0.367148731028, 2.22614308728, 1.4006549815, 0.413758183504, 0.793233880667, 0.5284075386, 1164.60665302, 1936.81971416};
static const double MlpW1[32][27] = {
    {0.0271704058176, 0.0205348449559, 0.0234573040743, 0.0123658784128, 0.0115883917403, -0.000150360553285, -0.00112995879254, 0.000691151888406, 0.00854729719815, -0.0034216106789, -0.00593403842058, -0.00946625421592, 0.0019086980463, -0.00592152301416, 0.0102939794873, -0.0137500923501, -0.00208822130006, -0.00677185369209, -0.0138443163212, -0.00804097059166, 0.00227279296684, 0.00241933716285, -0.00424929418982, -0.0132588993734, -0.00753837011498, -0.00541445595078, 0.00720313618095},
    {-1.02544787344e-46, 2.21921047583e-46, 1.58094514771e-46, -6.99642310023e-47, 3.29419957766e-46, 5.89610630457e-38, -7.31390015061e-45, -5.13736723569e-46, -2.68128469944e-46, 5.75874228749e-47, 3.83347011278e-46, -3.73541191873e-47, 5.87118216064e-47, 3.0822186734e-47, 3.12620083494e-46, 3.16269715022e-36, -5.84719730869e-47, -1.31562415831e-46, 1.5187924174e-45, -2.15261278339e-47, 3.18210012377e-46, -1.62473912077e-46, -9.10473329892e-47, -2.1019064743e-46, -1.17800138367e-44, 4.08415884335e-47, 1.23201640854e-46},
    {-0.0420158570985, -0.0165283860177, -0.079087429418, -0.0236008188391, -0.117960187949, -0.0711921666674, -0.08542790726, 0.000529791220816, -0.0275737545879, -0.143511196986, -0.220111890559, -0.182097569819, -0.0340644919911, 0.0939080540565, 0.0812393172391, 0.103828536894, 0.137158677794, 0.0670664124168, 0.135329680999, 0.0454422634088, 0.0239084184258, 0.0923590482552, 0.0293766740643, 0.0258057340108, -0.104204975741, -0.269976437204, -0.0192593107487},
    {-0.0300707916555, -0.0897538061105, -0.13821699609, -0.131161489054, 0.00303408892273, -0.00422258237531, 0.0445725461124, -0.0283737202431, 0.0330326015448, 0.130853599293, 0.146393567742, 0.107406356408, 0.108813502555, 0.0918295867397, -0.0543042169172, 0.150432662808, 0.119460202282, 0.157683895465, 0.175545301569, 0.0178500273031, -0.103009092979, -0.0222428661182, 0.048809507752, 0.0952294324607, -0.133710466271, 0.31309434811, -0.0205991708877},
    {-0.0318760699768, -0.0301587166434, -0.0358289585261, -0.00807046179744, -0.0114170581755, 0.00359162078263, 0.00940340995447, -0.0130837343816, -0.00253659440812, 0.0166890211511, 0.0213877161639, 0.0109934543071, 0.0168818136233, 0.00427178313466, -0.0155980775092, 0.0151323265695, -0.00265467395488, 0.00513549345317, 0.00552348576999, 0.00697774555173, -0.0158269457621, -0.0170351220816, -0.00165489152527, 0.013421136086, -0.0201110584665, 0.0446423778551, -0.0101218478262},
    {-0.12528051439, 0.0538107808374, 0.0364209228126, 0.0477289613992, 0.0270180769649, 0.0194486810219, -0.00675397857121, 0.0038678407358, -0.0394092788889, -0.0251848177917, -0.0256632853193, 0.0219662741839, -0.0350843274692, 0.00889823435307, 0.0526148205075, 0.00979870875164, 0.0739352382104, -0.0189697096215, 0.0469662346586, -0.0228123985146, 0.084151811777, 0.082306270622, 0.0538559616936, 0.0318836951198, 0.122284768379, -0.0637863024175, 0.0277373368527},
    {-0.0121049685348, -0.00551936612301, -0.02096691091, -0.00609569903751, -0.0314965323834, -0.017921874634, -0.0236898266893, -0.000666708147906, -0.00808902476264, -0.0390768597345, -0.0531577916309, -0.0458649239126, -0.00890451479237, 0.025281972891, 0.0195524203295, 0.0275702545331, 0.033542063162, 0.0173097804815, 0.0317244163273, 0.0113996120852, 0.00866719830227, 0.0212581270782, 0.00570334296731, 0.00589074416477, -0.0252096503325, -0.0678656209454, -0.00498276374713},
    {0.0274310241593, 0.0233153436902, 0.0531640698053, 0.0419441779019, 0.010471254452, 0.0149684078137, 0.0125050375258, 0.00559573024047, -0.00866946282493, 0.0013428210423, -0.0315392894946, -0.0295003040522, 0.00505575572672, -0.0212505845487, 0.00436689313427, -0.0486006571504, -0.0544439268829, -0.0758880020218, -0.0950362733931, -0.0157749489838, -0.00452858363515, -0.0234353486497, -0.0382316492113, -0.058399458924, -0.0334046763436, -0.0175388961458, -0.000637355043428},
    {0.0272093505319, 0.0219756465947, 0.0491617355438, 0.0403756948747, 0.0107453113177, 0.0162836379268, 0.0087843536502, 0.0025789177946, -0.00763926388178, 0.00414816370972, -0.0285809927965, -0.0286984345125, 0.0051152280824, -0.0225557400864, 0.00443785465518, -0.047431333864, -0.0456561217626, -0.0725958702573, -0.089089107803, -0.0131179349654, -0.00225785507106, -0.0241142228511, -0.0378843062763, -0.0575424905905, -0.0305841396074, -0.0157361364263, 0.00377756541178},
    {0.0858861055794, 0.0722174477506, 0.120111459895, 0.132530634667, 0.0739194710894, 0.0427171934281, 0.0521688476476, 0.0225622462236, 7.21966873744e-05, -0.00377238979793, -0.0417694344588, -0.0548388288321, 0.0198212260932, -0.0382605438074, -0.0310161579879, -0.0837054905554, -0.122408809204, -0.161858113283, -0.153506600873, -0.0141758355327, -1.33131703494e-05, -0.0935931032018, -0.135397819404, -0.205262708419, -0.109113488342, -0.0202867278119, -0.0584832355665},
    {-0.214539676729, 0.0892106813573, 0.0578373350396, 0.0796800478743, 0.0488376987104, 0.0410377379398, -0.00558212204311, 0.00694444647773, -0.0641711477958, -0.0485506398945, -0.0458203363923, 0.0357447327625, -0.0604588263531, 0.0121108596369, 0.0874365250197, 0.0153534003307, 0.126123218522, -0.030898139203, 0.077834359946, -0.0339683255674, 0.145000033909, 0.1456687348, 0.0919658946145, 0.0656692033912, 0.20748437177, -0.111184405593, 0.0535806287077},
    {-0.0716678072896, 0.0511751817394, -0.0107637582012, 0.0596274887326, 0.100865979888, 0.0994552868368, 0.131295469783, 0.0183103913498, -0.0403435816265, -0.0304556684934, 0.00149114189216, 0.0486609940885, -0.0361414665946, -0.0162408871135, -0.0167058058489, -0.0467148994625, -0.0340853257319, -0.015182628928, 0.0058139398284, -0.00781907323281, 0.0768723975186, 0.123662293819, 0.0918811300529, 0.0705079908656, 0.15234288465, -0.0284649531071, 0.0438527261908},
    {-0.149032651209, 0.061452461051, 0.0269316768435, 0.0603568932679, 0.0336903739921, 0.0305015038585, -0.00784610233711, 0.00660557052311, -0.0353581976332, -0.0395367061867, -0.0269654612526, 0.0283753777516, -0.0411442872187, 0.0057432425894, 0.0579945355264, 0.0227200482646, 0.0812674853976, -0.0303135895712, 0.0676830832579, -0.0295233999818, 0.105304129381, 0.0966845479887, 0.0660459582939, 0.0374778918664, 0.145244139758, -0.0737397603558, 0.0357925318467},
    {-0.020536566448, 0.00317741428724, -0.00258332652576, 0.0223033011939, 0.0407310736719, 0.0457856276293, 0.0488739531944, 0.00334651315443, 0.00134896300699, -0.00755183629618, 0.00609816778854, 0.0168836568719, -0.00974842525279, 0.00655850865567, -0.00508884850377, -0.0093912035066, 0.00519012648905, -0.0136958291338, 0.00486040125372, 0.00514487492949, 0.021701267015, 0.00923353040364, 0.0334652591597, 0.0215488440951, 0.0505261223122, -0.00351161071526, 0.00491122294021},
    {0.238240992652, 0.00800710917399, 0.0866291246476, 0.0140105327778, 0.1483919781, -0.0239800123409, 0.133073809579, -0.0339290107566, 0.170826347273, 0.196083762313, 0.109125100137, 0.0227113579267, 0.105469141572, 0.0956252764155, 0.0467266288658, 0.0958468034826, 0.0716989499127, 0.0409453782037, 0.00588295258885, 0.0247793506074, -0.120948155303, -0.0535408477264, -0.0176426259426, -0.0221664544445, -0.182891876301, 0.231280338147, -0.0741893503714},
    {-0.0945569431261, 0.0574170916691, -0.0298045224136, 0.147652670926, 0.0847285433588, 0.0808393168218, 0.148142622946, 0.0399221041367, -0.0997230058391, -0.0571230463744, 0.0218139129961, 0.0972307345434, -0.0428485806584, -0.0244248239905, -0.0847876365337, -0.0664767990471, 0.00926834421604, -0.0371274475399, 0.0697083896954, 0.00500793074018, 0.00473846223585, 0.0454285019359, 0.122669135877, 0.103627609987, 0.241780962625, -0.00582014293309, 0.0821278352863},
    {0.0433590915142, -0.0237302723898, -0.0157433040161, -0.056903834323, 0.00102419148485, -0.0163033044191, 0.0157841425033, -0.00168258823587, 0.0802406221524, 0.116183726555, 0.07413859667, 0.0510032267373, 0.0615498414676, 0.0532943354554, -0.0167955003436, 0.0606704265789, 0.106449769491, 0.0944596736234, 0.102048892206, 0.0348304346949, -0.0398127240049, -0.02065700113, -0.000279394348082, 0.000727849477275, -0.0809511664539, 0.16864490102, -0.0320296117032},
    {0.00744254804558, 0.00213167600985, -0.00921291788192, 0.00796925868929, 0.00121297493393, 9.55369193996e-05, 0.00364286495731, 0.00264928859183, -0.0105091435874, -0.00876395530574, 0.000265523280948, 0.00705796407812, -0.00346359940402, -0.0119070518785, -0.0143849327033, -0.00351703557295, -0.0041918610917, -0.000641296489426, 0.00873025625386, -0.00387663129839, -0.00238024060251, 0.00679599882561, 0.0119122454976, 0.011823042012, 0.0169198873866, -0.00241280885858, 0.00621424587329},
    {-0.00126615834965, -0.00042388298629, 0.00263526812543, -0.00590405148258, -0.00423149871909, -0.00906648759642, -0.0103085574984, -0.00117737434243, -0.0027361129466, -0.00337493611081, -0.00375413490236, -0.00292777633256, -0.00116108416282, 0.00188313565498, 0.00359174001731, 0.00363551033551, 0.00171825845273, 0.00159242629052, 0.00211671171534, 7.7895790703e-05, -0.000440678663812, 0.00129448905347, -0.000473588783598, -0.00183582338336, -2.19953531977e-05, -0.00615020004782, -0.000410858291084},
    {0.074967791265, -0.0128241329009, 0.00993266968377, 0.00561825609336, 0.0103743726803, 0.0157103883441, 0.0311377039025, -0.00415683288292, 0.0482234308044, 0.0563808448927, 0.0330891815288, 0.00775197122668, 0.0381030122575, 0.00285680585465, -0.00753959994902, -0.00907616409812, -0.0218095160348, -0.00934311656786, -0.0388953089063, 0.00526908117418, -0.043595534334, -0.0584080910777, -0.0340020998317, -0.0380284682679, -0.0928002897043, 0.0826873960489, -0.0269101169172},
    {-0.0670722005783, -0.019289346327, 0.0716774384231, -0.178001297305, -0.110914345885, -0.262329403114, -0.325971614605, -0.0219406084395, -0.0526707915202, -0.102721830003, -0.116585330019, -0.101479700292, -0.0346298738107, 0.0856789755856, 0.131202311253, 0.125932795405, 0.0753844266068, 0.0439660854825, 0.0641352987922, 0.00437678529911, 0.0236242730841, 0.0518837048585, -0.0274089362737, -0.0650883978417, -0.0128036569422, -0.197416710379, -0.0260131787069},
    {-0.101562752606, 0.074794063997, -0.0303509601886, 0.102292294206, 0.121906928722, 0.114398902607, 0.137473777069, 0.0217859572963, -0.0449737499984, -0.0309396534193, 0.0015008403688, 0.0656722207011, -0.0463851024447, -0.0174945004837, -0.00839411081058, -0.0646953398421, -0.0175558223565, -0.0127924246328, 0.0249996919239, 0.00107956418437, 0.0878510444283, 0.151952650778, 0.112543891086, 0.0899574574455, 0.19081698844, -0.0379358241237, 0.0582861685838},
    {0.113744100504, -0.0033314184928, -0.108328416614, 0.0599913258575, 0.000600240548985, -0.00625421914097, 0.0210869710786, 0.0314449716554, -0.134038372652, -0.110834531799, 0.000637892710123, 0.0805411440267, -0.0414396759811, -0.155629056279, -0.200455026385, -0.045375774532, -0.0774598637862, 0.00151863475076, 0.0803965274611, -0.0709653473181, -0.0521302014223, 0.107835836154, 0.138808965534, 0.13972625739, 0.188859716433, -0.0423956231293, 0.0581001648123},
    {0.037193673696, 0.0315540744219, 0.0522860732181, 0.0579622409211, 0.0321543815489, 0.0185233892675, 0.0230808313906, 0.0101050912514, 0.000693440529066, -0.00160314378778, -0.0181261540992, -0.0237653551904, 0.00863984110419, -0.017576366959, -0.0129036851174, -0.0352209379754, -0.0535300050375, -0.0704591367026, -0.06665516545, -0.00635180355883, -0.000319564358444, -0.041292620158, -0.058912259309, -0.0897066056707, -0.047749194393, -0.00920272422566, -0.0251017011782},
    {0.0736514941252, 0.0600886173073, 0.104560137193, 0.115301948504, 0.0625173205378, 0.0373555781046, 0.0472051018575, 0.0160839033341, -3.83985120654e-05, 0.00148014104127, -0.0356624320054, -0.0500019231848, 0.0174233892059, -0.0325349112737, -0.0242460662915, -0.0776126910617, -0.100458855408, -0.144560511976, -0.143059466391, -0.00883341617314, 0.00270338442874, -0.0842987885707, -0.114352919293, -0.178208596436, -0.0939445550262, -0.0182596312746, -0.0466750305116},
    {0.154598723296, 0.0235870880922, 0.0484957830729, 0.00553016003144, 0.101741387254, -0.0103918992164, 0.0678465193075, -0.0149178670557, 0.112860023638, 0.0966182163349, 0.0588296108229, 0.0189329608209, 0.0633558068898, 0.0399931359735, 0.0242627596718, 0.0490676192009, 0.0474839410616, 0.0279217582318, 0.0273416945826, 0.0239911631524, -0.0530999656068, -0.0375853170738, 0.00955402323471, -0.0583250355112, -0.105757976338, 0.138965959712, -0.0405947092465},
    {-0.14593916167, -0.139860182885, -0.168166114711, -0.0383273802679, -0.0524066439449, 0.0151334659044, 0.0444461023355, -0.0631765221997, -0.0103698506433, 0.0749726039638, 0.10005297493, 0.0504181036626, 0.0786902404867, 0.0208286233264, -0.0715544732148, 0.0725353306354, -0.0119506916659, 0.0192469072989, 0.0252400681585, 0.0331875884621, -0.0764374803097, -0.082006600522, -0.00459505852654, 0.0599209650337, -0.0939506382947, 0.20700972099, -0.0509444428784},
    {0.0881822476114, -0.00402509752629, -0.0734489760131, 0.0517492538658, 0.00455344887468, -0.0045787548366, 0.00974107542844, 0.0251032536807, -0.0990391165059, -0.0806537775444, 0.00126774015663, 0.0600470187975, -0.0303289361022, -0.11942338621, -0.147525296026, -0.0335605677945, -0.0552269677694, 0.00301530902274, 0.0607161322294, -0.0510651476735, -0.0449965551794, 0.0741816678832, 0.096554675126, 0.0996539843422, 0.138025854798, -0.0283240508702, 0.0384209564323},
    {-0.00512640609776, -0.0190454566919, -0.0309225159271, -0.0213998030865, -0.00466636380698, 0.000230048883674, 0.00895674788447, -0.00838922131998, 0.00495756698474, 0.0267186930264, 0.0283521472394, 0.0179821300739, 0.0193024918854, 0.018090160885, -0.00331931421657, 0.0258979004415, 0.0198230517428, 0.0193481296549, 0.0231124956736, 0.00657089255651, -0.0225201780383, -0.000630439870429, 0.011942265613, 0.0210830723179, -0.0226052664521, 0.0563733589583, 0.00121918604992},
    {-0.0409227048574, -0.0210628260136, 0.0198587431464, -0.107625041991, -0.0912593282383, -0.0927283007482, -0.18468940278, 0.0407173453014, -0.00560526127586, -0.0769688052469, -0.098526145422, -0.0986671096973, -0.0225662495323, 0.0786532202947, 0.0897101493981, 0.0813253785413, 0.107092817141, 0.0214086452518, 0.032794964411, -0.0119413061046, 0.0259251569008, 0.0551828340713, -0.00393136039115, -0.0266649239185, -0.0647221177551, -0.149088179437, -0.0277892507862},
    {-0.0158063885465, 0.0121554870128, -0.0106229604815, 0.0406032105242, 0.0190271989486, 0.0225765198374, 0.0346787635709, 0.0120490490512, -0.0215879040152, -0.0124571995535, 0.00711481908128, 0.0253392571928, -0.00939918823469, -0.00897535127511, -0.0226276282692, -0.020236935293, -0.000254758333874, -0.00569928810006, 0.0186892041402, 0.00172521127787, 0.000624977250965, 0.00178969789553, 0.0323520292089, 0.024995896503, 0.0574242803408, 0.00171070814929, 0.0176207987877},
    {0.15993756419, 0.114226358952, 0.0789944287062, 0.0830254981973, 0.10839356692, 0.0319430444738, 0.125523508952, 0.0348262374863, 0.0407983305577, 0.0620826829027, -0.0186064890098, -0.0256643789704, 0.0438639623768, 0.0233793641247, -0.0370845885021, 0.0047294711359, -0.0566282227477, -0.0568579442133, -0.0194906831344, -0.0477775458687, -0.0518591972541, -0.095264491007, -0.131021027962, -0.312076204176, -0.117437145319, 0.0533592080943, -0.0344787504401}
};
static const double MlpB1[32] = {-0.010672135479, -0.0510846746534, 0.4691180852, 0.166543225841, 0.0322144664511, 0.338709262499, 0.128609871971, 0.0279578892009, 0.0305471566289, 0.236683763396, 0.591257522079, 0.197694811877, 0.371693028139, 0.00463369010232, 0.661002321327, 0.0188236971762, 0.223224391731, 0.00827412887604, 0.00499803863607, 1.26208962058, 0.173227706986, 0.261668645093, 0.141973436331, 0.102478437483, 0.212651021465, 0.380330478531, 0.155680189428, 0.0965850509645, 0.0265857349004, 0.138513341143, -0.0120321061568, 0.425297209649};
static const double MlpW2[32] = {0.0572643747068, 1.40730200635e-11, -0.546250017159, 0.597108647486, 0.0927678091252, -0.277448991701, -0.137531283577, 0.189407162991, 0.178902751432, 0.468766067568, -0.476255369394, -0.346189732108, -0.330759834, -0.114111454003, 0.579502416854, -0.457042887141, 0.338626504573, -0.0403394284556, -0.019292150506, 0.211094417323, -0.605940679623, -0.426589973142, -0.496117087496, 0.20422052247, 0.409814491544, 0.347764195145, 0.432298398636, -0.363321900727, 0.10661735895, -0.399224610821, -0.111009018544, 0.495529092398};
static const double MlpB2 = 0.149006508941;

static double MlpW1Norm[32][27];
static double MlpB1Norm[32];
static int MlpReady;

static void PrepareNetwork(void){
    for(int j = 0; j < 32; j++){
        double bias = MlpB1[j];
        for(int i = 0; i < 27; i++){
            double weight = MlpW1[j][i] / MlpStd[i];
            MlpW1Norm[j][i] = weight;
            bias -= weight * MlpMean[i];
        }
        MlpB1Norm[j] = bias;
    }
    MlpReady = 1;
}

static int NetworkScore(int player){
    if(!MlpReady) PrepareNetwork();
    int sign = player == 1 ? 1 : -1;
    double f[27];
    f[0] = (double)StateBlackValue * sign;
    for(int i = 0; i < 12; i++){
        f[1 + i] = (double)StateCounts[player - 1][i + 2];
        f[13 + i] = (double)StateCounts[2 - player][i + 2];
    }
    f[25] = (double)Initiative(StateCounts[player - 1]);
    f[26] = (double)Initiative(StateCounts[2 - player]);
    double out = MlpB2;
    for(int j = 0; j < 32; j++){
        double s = MlpB1Norm[j];
        for(int i = 0; i < 27; i++) s += MlpW1Norm[j][i] * f[i];
        out += MlpW2[j] * (s > 0.0 ? s : 0.0);
    }
    if(out > 30.0) out = 30.0;
    if(out < -30.0) out = -30.0;
    int value = (int)(out * 1200.0);
    if(value > 6000) value = 6000;
    if(value < -6000) value = -6000;
    return value;
}

// Rapfi self-play trained H32 evaluation network
int PositionScore(int player, int ply){
    (void)ply;
    return NetworkScore(player);
}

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
    if(count > 1) PolicyCnnSortMoves(moves, count, player);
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

#ifdef _WIN32
#define AIW_WORKERS 8
typedef struct {
    int score[ai_max_depth + 1];
    int depth;
    unsigned long nodes;
} LineResult;

int AiWorkerMain(int argc, char **argv){
    if(argc < 9 || strlen(argv[7]) != 225) return 2;
    int side = atoi(argv[2]), forbid = atoi(argv[3]);
    int row = atoi(argv[5]), col = atoi(argv[6]);
    if((side != 1 && side != 2) || (forbid != 1 && forbid != 2)) return 2;
    if(row < 1 || row > 15 || col < 1 || col > 15) return 2;
    HANDLE file = OpenFileMappingA(FILE_MAP_WRITE,FALSE,argv[8]);
    if(!file) return 3;
    LineResult *line = MapViewOfFile(file,FILE_MAP_WRITE,0,0,sizeof *line);
    CloseHandle(file);
    if(!line) return 4;
    InitBoard();
    for(int i = 0; i < 225; i++){
        int value = argv[7][i] - '0';
        board[i / 15 + 1][i % 15 + 1] = value == 1 || value == 2 ? value : 0;
    }
    if(GetPiece(row,col) != 0){
        UnmapViewOfFile(line);
        return 5;
    }
    PrepareRoot(side,forbid);
    PatternActive = 0;
    uint64_t state_key = PositionKey;
    PlacePiece(row,col,side);
    UpdatePatterns(row,col,side);
    PositionKey = state_key ^ HashStone[side - 1][row * 16 + col] ^ (UINT64_C(3) << 62);
    memset(HashTable,0,sizeof HashTable);
    AiSearch search = {atof(argv[4]),0,0,forbid};
    for(int depth = 1; depth <= ai_max_depth; depth++){
        int score = -Search(&search,3 - side,depth - 1,1,-ai_infinity,ai_infinity);
        if(search.stopped) break;
        line->score[depth] = score;
        line->depth = depth;
        if(abs(score) >= ai_mate - 1000) break;
    }
    line->nodes = search.nodes;
    UnmapViewOfFile(line);
    return 0;
}

static int CompareLines(LineResult *lines[], int count, AiMove moves[], AiResult *result){
    int minimum = result->depth;
    int common = ai_max_depth;
    for(int i = 0; i < count; i++){
        if(!lines[i] || lines[i]->depth < 1 || lines[i]->depth > ai_max_depth) return 0;
        if(abs(lines[i]->score[lines[i]->depth]) < ai_mate - 1000 && lines[i]->depth < common) common = lines[i]->depth;
    }
    int best = -ai_infinity;
    for(int i = 0; i < count; i++){
        int depth = lines[i]->depth;
        if(abs(lines[i]->score[depth]) < ai_mate - 1000) depth = common;
        if((depth < minimum || depth < 1) && abs(lines[i]->score[depth]) < ai_mate - 1000) return 0;
        result->nodes += lines[i]->nodes;
        if(lines[i]->score[depth] > best){
            best = lines[i]->score[depth];
            result->row = moves[i].row;
            result->col = moves[i].col;
            result->score = best;
            result->depth = depth;
        }
    }
    return 1;
}

static void FallbackThink(int player, int forbid, double start, double seconds, AiResult *preview, AiResult *result){
    double left = seconds - (AiNow() - start);
    AiResult late;
    if(left > 0.05 && Think(player,forbid,left,&late)){
        late.seconds = AiNow() - start;
        *result = late;
    } else {
        *result = *preview;
        result->seconds = AiNow() - start;
    }
}

int AiParallelThink(int player, int forbid, double seconds, AiResult *result){
    if(!result || !(seconds > 0)) return 0;
    const char *off = getenv("AI_NO_PARALLEL");
    const char *limit = getenv("AI_WORKERS");
    int workers = limit ? atoi(limit) : AIW_WORKERS;
    SYSTEM_INFO info;
    GetSystemInfo(&info);
    if(workers > AIW_WORKERS) workers = AIW_WORKERS;
    if(workers > (int)info.dwNumberOfProcessors) workers = (int)info.dwNumberOfProcessors;
    if((off && atoi(off)) || workers < 2 || seconds < 0.25) return AiThink(player,forbid,seconds,result);

    double start = AiNow();
    double preview_time = seconds * 0.18;
    if(preview_time > 0.65) preview_time = 0.65;
    if(preview_time < 0.05) preview_time = 0.05;
    AiResult preview;
    if(!Think(player,forbid,preview_time,&preview)) return 0;
    if(preview.score >= ai_score_win){
        preview.seconds = AiNow() - start;
        *result = preview;
        return 1;
    }

    AiMove moves[ai_max_moves];
    PrepareRoot(player,forbid);
    PatternActive = 1;
    int count = CollectMoves(moves,player,forbid,1,0);
    PatternActive = 0;
    if(count <= 0){
        preview.seconds = AiNow() - start;
        *result = preview;
        return 1;
    }
    if(moves[0].attack == ai_score_win){
        preview.row = moves[0].row;
        preview.col = moves[0].col;
        preview.score = moves[0].attack;
        preview.depth = 0;
        preview.seconds = AiNow() - start;
        *result = preview;
        return 1;
    }
    int blocks = 0;
    for(int i = 0; i < count; i++){
        if(moves[i].defend == ai_score_win) moves[blocks++] = moves[i];
    }
    if(blocks) count = blocks;
    if(count > 1) PolicyCnnSortMoves(moves, count, player);
    if(workers > count) workers = count;
    if(workers < 2){
        FallbackThink(player,forbid,start,seconds,&preview,result);
        return 1;
    }

    AiMove candidates[AIW_WORKERS];
    for(int i = 0; i < workers; i++) candidates[i] = moves[i];
    if(preview.row >= 1 && preview.col >= 1){
        int found = -1;
        for(int i = 0; i < workers; i++){
            if(candidates[i].row == preview.row && candidates[i].col == preview.col){
                found = i;
                break;
            }
        }
        if(found >= 0){
            AiMove t = candidates[0]; candidates[0] = candidates[found]; candidates[found] = t;
        } else {
            for(int i = workers - 1; i > 0; i--) candidates[i] = candidates[i - 1];
            AiMove pm = {0};
            pm.row = preview.row;
            pm.col = preview.col;
            candidates[0] = pm;
        }
    }

    double end = start + seconds - 0.04;
    if(AiNow() >= end - 0.05){
        FallbackThink(player,forbid,start,seconds,&preview,result);
        return 1;
    }
    char exe[1024], cells[226];
    DWORD size = GetModuleFileNameA(NULL,exe,sizeof exe);
    if(!size || size >= sizeof exe){
        FallbackThink(player,forbid,start,seconds,&preview,result);
        return 1;
    }
    for(int i = 0; i < 225; i++) cells[i] = '0' + GetPiece(i / 15 + 1,i % 15 + 1);
    cells[225] = 0;
    LineResult *lines[AIW_WORKERS] = {0};
    HANDLE files[AIW_WORKERS] = {0};
    HANDLE procs[AIW_WORKERS] = {0};
    int ready = 1;
    for(int i = 0; i < workers; i++){
        char name[80], command[1600];
        snprintf(name,sizeof name,"Local\\Gomoku_%lu_%d",GetCurrentProcessId(),i);
        HANDLE file = CreateFileMappingA(INVALID_HANDLE_VALUE,NULL,PAGE_READWRITE,0,sizeof(LineResult),name);
        if(!file){ ready = 0; break; }
        if(GetLastError() != ERROR_ALREADY_EXISTS) lines[i] = MapViewOfFile(file,FILE_MAP_READ,0,0,sizeof(LineResult));
        files[i] = file;
        if(!lines[i]){ ready = 0; break; }
        snprintf(command,sizeof command,"\"%s\" --aiw %d %d %.6f %d %d %s %s",
                 exe,player,forbid,end - 0.01,candidates[i].row,candidates[i].col,cells,name);
        STARTUPINFOA si = {0};
        PROCESS_INFORMATION pi;
        si.cb = sizeof si;
        if(!CreateProcessA(exe,command,NULL,NULL,FALSE,CREATE_NO_WINDOW,NULL,NULL,&si,&pi)){
            ready = 0; break;
        }
        CloseHandle(pi.hThread);
        procs[i] = pi.hProcess;
    }
    for(int i = 0; i < workers; i++){
        if(!procs[i]){ ready = 0; continue; }
        double left = end - AiNow();
        DWORD status = WaitForSingleObject(procs[i],left > 0 ? (DWORD)(left * 1000) : 0);
        DWORD code = 0;
        if(status != WAIT_OBJECT_0){
            TerminateProcess(procs[i],1);
            ready = 0;
        } else if(!GetExitCodeProcess(procs[i],&code) || code) ready = 0;
        CloseHandle(procs[i]);
    }
    int selected = 0;
    if(ready){
        AiResult chosen = preview;
        if(CompareLines(lines,workers,candidates,&chosen)){
            *result = chosen; selected = 1;
        }
    }
    for(int i = 0; i < workers; i++){
        if(lines[i]) UnmapViewOfFile(lines[i]);
        if(files[i]) CloseHandle(files[i]);
    }
    if(!selected) FallbackThink(player,forbid,start,seconds,&preview,result);
    else result->seconds = AiNow() - start;
    return 1;
}
#else
int AiWorkerMain(int argc, char **argv){
    (void)argc;
    (void)argv;
    return 2;
}

int AiParallelThink(int player, int forbid, double seconds, AiResult *result){
    return AiThink(player,forbid,seconds,result);
}
#endif


