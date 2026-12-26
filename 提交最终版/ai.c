//ai文件中，使用了由ai给出的算法框架，因此会有一些偏ai风格的语句，属于正常现象

#include "ai.h"
#include "board.h"
#include "game.h"
#include <stdlib.h>
#include <string.h>
#include <time.h>


#define hash_size 1048576
#define hash_mask (hash_size - 1)
#define mate_score 10000000    //必胜必败基准分
#define infinity 20000000
#define root_width 18    //搜索限制
#define search_width 12
#define max_depth 20
#define max_ply 24

enum {
    none, two, three, open_three,
    four, open_four, five
};

int dx[4] = {0,1,1,1};
int dy[4] = {1,0,1,-1};

//单线棋型表：中心为落子，两侧各四格，16 位编号直接查表
// 普通候选的两色棋型分放在一个整数的低、高 16 位，四方向求和互不进位。
unsigned int line_pair[65536];
unsigned char line_tab[65536];
int table_ok;

typedef struct {//置换表表项
    unsigned long long key;
    int score;
    short depth;
    unsigned char bound;
    unsigned char move;
} HashEntry;
HashEntry hash_tab[hash_size];

//Zobrist随机数，落子时异或即可更新局面编号
unsigned long long zobrist[2][256];
unsigned long long pos_key;


int pat_key[16][16][4];//单点线路编码
int pat_on;//增量开关
unsigned vac_bits[16];//记录空点
unsigned near_bits[16];
unsigned tact_bits[2][16];//记录威胁点
unsigned press_bits[2][16];// 记录有机会的点


int stone_cnt;//当前搜索局面里的棋子数量

//模型状态：整盘的棋型编号与分级计数，落子后只重算周围点
unsigned char pat_memo[2][177147];
unsigned char line_memo[2][1048576];
unsigned short grp_code[14][14][14][14];
int move_pol[2][16][16][2];
unsigned char force_val[2][16][16];

typedef struct {
    short value;
    short own;
    short defend;
    short stage;
} ModelCell;//四方向表
ModelCell point_val[2][2380];
ModelCell cell_val[2][16][16];
int model_cnt[2][14];
int board_val;
int history[256];//保存每一层的局面评价
int rule = 1;

// 每个点分别记录横、竖和两条斜线的棋型，落子只更新受影响的一条。
unsigned char dir_type[2][16][16][4];

typedef struct {//保存试落子前的状态，用于恢复局面
    unsigned char row,col,side,axis,type;
    ModelCell cell;
} Change;

typedef struct {//保存试落子前的局面，用于恢复增量状态
    unsigned nearby[16],tactical[2][16],pressure[2][16];
    int counts[2][14],value,size;
    Change changes[82];
} Snapshot;
Snapshot snapshots[225];
Snapshot *snap_cur;

typedef struct {//记录落子影响
    unsigned char row,col,axis,shift;
} Impact;
Impact aff_list[16][16][40];
int impact_cnt[16][16];

typedef struct {//记录搜索状态
    double deadline;
    unsigned long nodes;
    int stopped;
    int forbid;
} SearchState;
// 有界威胁空间搜索。只把完整的杀路视为胜，超时或缓存冲突一律保守返回。
unsigned th_path[16];
unsigned ref_bits[16];
unsigned def_bits[16];
// 只缓存完整搜索后没有找到杀法的局面；超时绝不写入缓存。

typedef struct {//失败缓存
    unsigned long long key;
    int budget;
} ThreatMiss;
ThreatMiss miss_tab[65536];
int link_on;

void InitModel();
void RefreshCell(int row, int col, int axis);
void InitImpact();
int FindThreat(SearchState *search, int side, int left, int threes,
               Move *first, unsigned char parent[]);

// ==================== 棋型基础与预计算 ====================
//对基本的棋形进行识别和处理

//统计一个整数里有多少个1，判断一条线上已有几颗棋子
int BitCount(int bits){
    int count = 0;
    while(bits){
        bits &= bits - 1;
        count++;
    }
    return count;
}

//LinePattern的辅助函数，判断成五连的点
int LineWins(int own, int blocked){
    int points = 0;
    for(int start = 0; start <= 4; start++){
        int window = 31 << start;
        if(!(blocked & window) && BitCount(own & window) == 4) points |= window & ~own;
    }
    return points;
}

//把一条线九格的分布转成棋型，0为空，1为己方，2为对方或者边界
int LinePat(int line[9]){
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
    //识别五连、冲四、活四、活三
    if(most == 5) return five;
    int wins = BitCount(LineWins(own,blocked));
    if(wins >= 2) return open_four;
    if(wins == 1) return four;
    if(most < 3) return most == 2 ? two : none;
    for(int i = 0; i < 9; i++){
        if((own | blocked) & (1 << i)) continue;
        if(BitCount(LineWins(own | (1 << i),blocked)) >= 2) return open_three;
    }
    return three;
}

//对一条线上的棋形进行评估
int ModelPat(int line[11], int strict){//输入序列和黑白规则
    int key = 0;
    for(int i = 0; i < 11; i++) key = key * 3 + line[i];
    if(pat_memo[strict][key] != 255) return pat_memo[strict][key];
    //对序列进行编码
    int left = 5;
    int right = 5;
    while(left > 0 && line[left - 1] != 2) left--;
    while(right < 10 && line[right + 1] != 2) right++;//找出连续区域
    int first = 5;
    int last = 5;
    while(first > 0 && line[first - 1] == 1) first--;
    while(last < 10 && line[last + 1] == 1) last++;//统计长度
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
            int next = ModelPat(shifted,strict);
            if(next == 13 && counts[13] < 2) wins[counts[13]] = i;
            counts[next]++;
        }//采取试落子的方式，递归判断棋形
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
    }//返回识别到的棋形
    pat_memo[strict][key] = (unsigned char)type;
    return type;
}

//ModelPat的辅助函数
int DirType(int key, int player, int strict){
    if(player == 2) key = ((key & 0x55555) << 1) | ((key & 0xaaaaa) >> 1);
    if(!strict) key = (key & 0x3fffc) | 0xc0003;//用复杂的数字可以加快速度（也许）
    if(line_memo[strict][key] == 255){
        int line[11];
        line[5] = 1;
        for(int i = 0; i < 11; i++){
            if(i == 5) continue;
            int index = i < 5 ? i : i - 1;
            int state = key >> ((9 - index) * 2) & 3;
            line[i] = state == 0 ? 0 : state == 1 ? 1 : 2;
        }
        line_memo[strict][key] = (unsigned char)ModelPat(line,strict);
    }
    return line_memo[strict][key];
}

//对四个方向的棋形进行统一处理
int GroupType(int types[4], int strict){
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

//计算棋形，根据棋形进行打分，分为进攻分，防守分，局面分
ModelCell PointScore(int a, int b, int c, int d, int strict){
    int types[4] = {a,b,c,d};
    int stage = GroupType(types,strict);
    int pot[14] = {0,0,0,1,2,3,6,9,11,22,30,36,220,450};
    int prio[14] = {0,0,1,3,6,10,20,32,40,110,150,190,2600,5000};
    if(stage == 1){
        ModelCell result = {0,0,0,stage};
        return result;
    }
    int value = pot[d] + pot[c] + (pot[b] + pot[a]) / 2;
    int order = prio[d] + prio[c] + (prio[b] + prio[a]) / 2;

    if(c >= 5 && d < 12){
        value += pot[c];
        order += prio[c] * 2;
    }
    if(stage == 8 || stage == 11){//对特殊棋形会有加分
        value += stage == 11 ? 145 : 95;
        order += stage == 11 ? 1600 : 1050;
    }
    if(stage == 12 && d < 12){
        value += 180;
        order += 2600;
    }
    int defend = d >= 9 ? order * 9 / 10 : order * 3 / 4;
    ModelCell result = {value,order,defend,stage};
    return result;
}

//预评分，这里会建立三个表，相加后得分即为预评结果。若找到高分点会进一步处理
void InitTables(){
    if(table_ok) return;
    memset(pat_memo,255,sizeof pat_memo);
    memset(line_memo,255,sizeof line_memo);
    int code = 0;
    for(int a = 0; a < 14; a++){
        for(int b = 0; b < 14; b++){
            for(int c = 0; c < 14; c++){
                for(int d = 0; d < 14; d++){//四方向表
                    unsigned short *id = &grp_code[a][b][c][d];
                    if(a > b) *id = grp_code[b][a][c][d];
                    else if(b > c) *id = grp_code[a][c][b][d];
                    else if(c > d) *id = grp_code[a][b][d][c];
                    else{
                        *id = (unsigned short)code;
                        point_val[0][code] = PointScore(a,b,c,d,0);
                        point_val[1][code] = PointScore(a,b,c,d,1);
                        code++;
                    }
                }
            }
        }
    }
    for(int key = 0; key < 65536; key++){
        int line[9];
        int value = key;
        line[4] = 1;
        for(int i = 8; i >= 0; i--){
            if(i == 4) continue;
            line[i] = value % 4;
            value /= 4;
        }
        line_tab[key] = (unsigned char)LinePat(line);//单线表
    }
    //每个方向最多先10000分，总和上限40000。
    int plain[7] = {0,10,100,1000,10000,10000,10000};
    for(int key = 0; key < 65536; key++){
        int reverse = ((key & 0x5555) << 1) | ((key & 0xaaaa) >> 1);
        line_pair[key] = plain[line_tab[key]] | (plain[line_tab[reverse]] << 16);
    }//换色表
    unsigned long long seed = 2026120601ULL;//生成zobrist键，过程为预先给每种棋子和位置的组合生成一个随机数，然后对各种信息通过异或进行混合，达到记录局面的目的。这样的好处是能够有效的区分不同的局面，用于增量缓存
    for(int side = 0; side < 2; side++){
        for(int point = 0; point < 256; point++){
            seed ^= seed << 13;
            seed ^= seed >> 7;
            seed ^= seed << 17;
            zobrist[side][point] = seed;
        }
    }
    InitImpact();//增量更新表
    table_ok = 1;
}

// ==================== 增量状态维护 ====================
//保存之前已有的评估，减少每次搜索的计算量

//以落子为中心对一条线编码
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
int PointPat(int row, int col, int player, int direction){
    int key = (pat_on ? pat_key[row][col][direction] : PointKey(row,col,direction)) >> 2 & 65535;
    if(player == 2) key = ((key & 0x5555) << 1) | ((key & 0xaaaa) >> 1);
    return line_tab[key];
}

//邻域搜索
void AddNear(int row, int col){
    stone_cnt++;
    //只把周围两格以内的空点作为候选
    int area = (31 << col) >> 2;
    vac_bits[row] &= ~(1u << col);
    for(int x = row - 2; x <= row + 2; x++){
        if(x >= 1 && x <= 15) near_bits[x] = (near_bits[x] | area) & vac_bits[x];
    }
}

//试落子前保存当前局面
void SavePos(){
    snap_cur = &snapshots[stone_cnt];
    snap_cur->size = 0;
    snap_cur->value = board_val;
    memcpy(snap_cur->nearby,near_bits,sizeof near_bits);
    memcpy(snap_cur->counts,model_cnt,sizeof model_cnt);
    memcpy(snap_cur->pressure,press_bits,sizeof press_bits);
    memcpy(snap_cur->tactical,tact_bits,sizeof tact_bits);
}

//撤销落子
void RestorePos(){
    Snapshot *p = &snapshots[stone_cnt];
    board_val = p->value;
    memcpy(near_bits,p->nearby,sizeof near_bits);//从保存中取回状态，恢复全局增量存储
    memcpy(model_cnt,p->counts,sizeof model_cnt);
    memcpy(press_bits,p->pressure,sizeof press_bits);
    memcpy(tact_bits,p->tactical,sizeof tact_bits);
    for(int i = 0; i < p->size; i++){
        Change m = p->changes[i];//恢复单点增量存储
        cell_val[m.side][m.row][m.col] = m.cell;
        dir_type[m.side][m.row][m.col][m.axis] = m.type;
    }
}

//建立落子影响表
void InitImpact(){
    for(int r = 1; r <= 15; r++){
        for(int c = 1; c <= 15; c++){
            for(int d = 0; d < 4; d++){
                for(int i = -5; i <= 5; i++){
                    int x = r - i * dx[d], y = c - i * dy[d];
                    if(!i || x < 1 || x > 15 || y < 1 || y > 15) continue;
                    int shift = (9 - (i < 0 ? i + 5 : i + 4)) * 2;
                    Impact item;
                    item.row = x;
                    item.col = y;
                    item.axis = d;
                    item.shift = shift;
                    aff_list[r][c][impact_cnt[r][c]++] = item;
                }
            }
        }
    }
}

//每轮搜索开始时重新建立一次增量状态
void InitPat(){
    for(int row = 1; row <= 15; row++) vac_bits[row] = 0xfffeu;
    memset(near_bits,0,sizeof near_bits);
    stone_cnt = 0;
    for(int row = 1; row <= 15; row++){
        for(int col = 1; col <= 15; col++){
            if(GetPiece(row,col)) AddNear(row,col);
            for(int i = 0; i < 4; i++) pat_key[row][col][i] = PointKey(row,col,i);
        }
    }
    //整盘棋型状态最后统一初始化
    InitModel();
}

//落子或撤子后同步更新附近棋型
void UpdatePat(int row, int col, int piece){
    if(piece){
        SavePos();
        AddNear(row,col);
        RefreshCell(row,col,-1);
    }
    else{
        stone_cnt--;
        vac_bits[row] |= 1u << col;
    }
    for(int i = 0; i < impact_cnt[row][col]; i++){
        Impact m = aff_list[row][col][i];
        int *key = &pat_key[m.row][m.col][m.axis];
        *key = (*key & ~(3 << m.shift)) | (piece << m.shift);
        if(piece && (vac_bits[m.row] & (1u << m.col))){
            RefreshCell(m.row,m.col,m.axis);
        }
    }
    snap_cur = NULL;
    if(!piece) RestorePos();
    pat_on = 0;
}

// ==================== 局面评估 ====================
//评估函数的主体
//手写的评估函数局限性是很大的。我借助ai分别尝试了直接使用别人的参数和自行训练神经网络，及一些自动化调参方法，都得到了极大的提升，相比于手写评估能达到百分之六十到八十的胜率。但是其代码实在有些过于复杂，我无法完全弄懂，因此没有保留在正式版代码中。

//把四个方向的棋型组合成整体评分
ModelCell CombineScore(unsigned char line[4], int strict){
    int code = grp_code[line[0]][line[1]][line[2]][line[3]];
    return point_val[strict][code];
}

//简单的评分函数，用于无法调用存储的临时情形。这里的思路需要一些解释，我认为在已有存储无法使用时应当新开一个存储空间而不是使用一个新函数，但ai表示在测试后这样速度会快一些，故保留。
ModelCell ModelScore(int row, int col, int player, int forbid){
    unsigned char line[4];
    int strict = player == 1 && forbid == 1;
    for(int axis = 0; axis < 4; axis++){
        int key = pat_on ? pat_key[row][col][axis] : PointKey(row,col,axis);
        line[axis] = DirType(key,player,strict);
    }
    return CombineScore(line,strict);
}

//发生变化时重新评分，并更新整个局面的缓存
void RefreshCell(int row, int col, int axis){
    int empty = axis >= 0 || !GetPiece(row,col);
    for(int side = 0; side < 2; side++){
        ModelCell *old = &cell_val[side][row][col];
        ModelCell current = {0,0,0,14};
        int d = axis < 0 ? 0 : axis;
        unsigned char before = dir_type[side][row][col][d];
        if(empty){
            unsigned char *line = dir_type[side][row][col];
            int strict = !side && rule == 1;
            if(axis >= 0){
                int type = DirType(pat_key[row][col][axis],side+1,strict);
                if(line[axis] == type) continue;//只计算有变化的地方
                line[axis] = type;
            }
            else{
                for(int i = 0; i < 4; i++) line[i] = DirType(pat_key[row][col][i],side+1,strict);
            }
            current = CombineScore(line,strict);
        }
        if(snap_cur){//记录旧状态方便回退
            Change change;
            change.row = row;
            change.col = col;
            change.side = side;
            change.axis = d;
            change.type = before;
            change.cell = *old;
            snap_cur->changes[snap_cur->size] = change;
            snap_cur->size++;
        }
        if(old->stage < 14) model_cnt[side][old->stage]--;
        int sign = side == 0 ? 1 : -1;
        board_val -= sign * old->value;
        *old = current;//更新
        if(current.stage == 12 || current.stage == 13 || current.stage == 1){
            tact_bits[side][row] |= 1u << col;
        }
        else tact_bits[side][row] &= ~(1u << col);
        if(current.stage == 1 || (current.stage >= 9 && current.stage <= 13)){
            press_bits[side][row] |= 1u << col;
        }
        else press_bits[side][row] &= ~(1u << col);
        board_val += sign * current.value;//整合变化的分数
        if(current.stage < 14) model_cnt[side][current.stage]++;
    }
}

//排除长连禁手
int BlackFour(int row, int col, int direction){
    int points = 0;
    //试落子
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
        if(points >= 2) return open_four;
    }
    if(points == 1) return four;
    return three;
}

//对棋形直接打分，防止重复计算
int TempoScore(int count[]){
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

//整盘初始化棋型状态，遍历所有空点。仅在每手棋开始思考时调用一次，后续都用前面一个函数
void InitModel(){
    memset(cell_val,0,sizeof cell_val);
    memset(model_cnt,0,sizeof model_cnt);
    board_val = 0;
    for(int side = 0; side < 2; side++){
        for(int row = 1; row <= 15; row++){
            for(int col = 1; col <= 15; col++) cell_val[side][row][col].stage = 14;
        }
    }
    pat_on = 1;
    for(int row = 1; row <= 15; row++){
        for(int col = 1; col <= 15; col++) RefreshCell(row,col,-1);
    }
    pat_on = 0;
}

//对之前的一些打分进行整合
int PositionScore(int player, int ply){
    int prev = ply > 0 ? history[ply - 1] : board_val;
    int basic = (3 * board_val + prev) / 4;
    int value = player == 1 ? basic : -basic;
    value += TempoScore(model_cnt[player - 1]) - TempoScore(model_cnt[2 - player]) / 3;
    if(value > 6000) value = 6000;
    if(value < -6000) value = -6000;
    return value;
}

// ==================== 走法生成与排序 ====================

//传入一整行的候选点，然后通过位运算，对所有候选点进行遍历
int TakeCol(unsigned *bits){
    unsigned value = *bits;
    int col = 1;
    while(!(value & (1u << col))) col++;
    *bits &= value - 1;//清除最低位的1
    return col;
}

//着法评分
int MoveScore(int row, int col, int player, int forbid){
    if((player != 1 && player != 2) || GetPiece(row,col) != 0) return invalid_score;
    move_pol[player - 1][row][col][0] = 0;
    move_pol[player - 1][row][col][1] = 0;
    force_val[player - 1][row][col] = 0;
    InitTables();
    //禁手预筛
    int types[4];
    int pot = 0;
    int four_cnt = 0;
    int win_flag = 0;
    for(int i = 0; i < 4; i++){
        types[i] = PointPat(row,col,player,i);
        if(types[i] >= open_three) pot++;
        if(types[i] == four) four_cnt++;
        if(types[i] == open_four) four_cnt += 2;
        if(types[i] == five) win_flag = 1;
    }
    //成五或黑棋可疑点则试落子
    int b_rule = player == 1 && forbid == 1;
    int trial = win_flag || (b_rule && (pot >= 2 || four_cnt));
    if(trial) PlacePiece(row,col,player);
    int won = win_flag && ifsuccess(row,col,player);
    //成五直接返回胜利分，黑棋还要排除长连禁手
    if(won){
        int score = win_score;
        if(b_rule && ForbidLong(row,col)) score = invalid_score;
        RemovePiece(row,col);
        return score;
    }
    //黑棋可能出现三三或四四时，做完整禁手判断
    if(b_rule && (pot >= 2 || four_cnt >= 2) && ifforbid(row,col)){
        RemovePiece(row,col);
        return invalid_score;
    }
    //按方向累加棋型分，再加组合棋型分
    int value[7] = {0,10,100,1000,10000,100000,win_score};
    int score = 0;
    int fours = 0;
    int threes = 0;
    for(int i = 0; i < 4; i++){
        int type = types[i];
        //九格查表看不到更远的黑子，高威胁方向用真实棋盘复核
        if(b_rule && (type == four || type == open_four)) type = BlackFour(row,col,i);
        score += value[type];
        if(type == four) fours++;
        if(type == open_three) threes++;
    }
    //双四、四三、双三额外加分
    if(fours >= 2) score += 100000;
    else if(fours >= 1 && threes >= 1) score += 50000;
    else if(threes >= 2) score += 20000;
    //同等棋型优先靠近中心
    score += 14 - abs(row - 8) - abs(col - 8);
    force_val[player - 1][row][col] = fours > 0;
    ModelCell model = pat_on && forbid == rule ? cell_val[player - 1][row][col]
                                                          : ModelScore(row,col,player,forbid);
    move_pol[player - 1][row][col][0] = model.own;
    move_pol[player - 1][row][col][1] = model.defend;
    if(trial) RemovePiece(row,col);
    return score;
}

//对于威胁不大的情况快速评分，减少运算
int PlainMoveScore(Move *m, int row, int col, int player){
    unsigned int pair = 0;
    for(int d = 0; d < 4; d++){
        int key = (pat_key[row][col][d] >> 2) & 65535;
        pair += line_pair[key];
    }
    int black = pair & 65535;
    int white = pair >> 16;
    if(black >= 2000 || white >= 2000) return 0;//如果分数过高，采用MoveScore进行评分
    int center = 14 - abs(row - 8) - abs(col - 8);
    int order = cell_val[player-1][row][col].own + cell_val[2-player][row][col].defend;
    int own = player == 1 ? black : white;
    int other = player == 1 ? white : black;
    m->row = row;
    m->col = col;
    m->score = order * 16 + center;
    m->attack = own + center;//填写进攻分和防守分
    m->defend = other + center;
    return 1;
}

//在经过前面一系列很复杂很痛苦的操作后，我们终于可以给出候选点，并给出它们的排序
int GenMoves(Move moves[max_moves], int player, int forbid, int sorted, int all){
    if(moves == NULL || (player != 1 && player != 2)) return 0;
    unsigned local[16] = {0};
    unsigned *nearby = near_bits;
    int stones = stone_cnt;
    int cnt = 0;
    if(!pat_on){
        nearby = local;
        stones = 0;
        for(int row = 1; row <= 15; row++){
            for(int col = 1; col <= 15; col++){
                if(!GetPiece(row,col)) continue;
                stones++;
                int area = (31 << col) >> 2;
                for(int x = row - 2; x <= row + 2; x++){
                    if(x >= 1 && x <= 15) nearby[x] |= area & 0xfffeu;
                }
            }
        }
    }
    //空棋盘时走天元
    if(stones == 0){
        moves[0].row = 8;
        moves[0].col = 8;
        moves[0].attack = MoveScore(8,8,player,forbid);
        moves[0].defend = 0;
        moves[0].score = moves[0].attack;
        return 1;
    }
    //优先领域搜索
    for(int pass = 0; pass < 2 && cnt == 0; pass++){
        for(int row = 1; row <= 15; row++){
            //全盘搜索
            unsigned bits = pass || all ? 0xfffeu : nearby[row];
            while(bits){
                int col = TakeCol(&bits);
                if(GetPiece(row,col)) continue;
                //根据威胁程度选择不同的评分路径
                if(pat_on && forbid == rule && PlainMoveScore(&moves[cnt],row,col,player)){
                    cnt++;
                    continue;
                }
                int attack = MoveScore(row,col,player,forbid);
                if(attack == invalid_score) continue;
                int defend = MoveScore(row,col,3 - player,forbid);
                if(defend == invalid_score) defend = 0;//如果判禁手打0
                moves[cnt].row = row;
                moves[cnt].col = col;
                moves[cnt].attack = attack;
                moves[cnt].defend = defend;
                if(attack == win_score) moves[cnt].score = 3000000 + attack;//高威胁棋形会直接加高分数
                else if(defend == win_score) moves[cnt].score = 2000000 + attack;
                else{
                    int model = move_pol[player - 1][row][col][0] + move_pol[2 - player][row][col][1];
                    moves[cnt].score = model * 16 + 14 - abs(row - 8) - abs(col - 8);
                }
                cnt++;
            }
        }
    }
    //插入排序，给出候选点
    if(!sorted) return cnt;
    for(int i = 1; i < cnt; i++){
        Move current = moves[i];
        int j = i;
        while(j > 0 && moves[j - 1].score < current.score){
            moves[j] = moves[j - 1];
            j--;
        }
        moves[j] = current;
    }
    return cnt;
}

// ==================== 搜索计时 ====================
//记录时间
double Now(){
    return (double)clock() / CLOCKS_PER_SEC;
}

//到时间后立即停止
int TimeUp(SearchState *search){
    if(Now() >= search->deadline) search->stopped = 1;
    return search->stopped;
}

// ==================== 威胁空间搜索 ====================
//寻找连续杀棋的着法，如果有则优先进行
//分享一些开发上的细节，在ai的建议下尝试了大量搜索方法，各种剪枝策略等，但是最后发现效果并不好，推测可能主要问题是评估函数需要与搜索方法配套，不适配的可能无法看到明显的提升。目前这个搜索方法为对完整版进行了一定简化后的版本

//威胁走法排序：先比总分，再比进攻分，最后按行列稳定排序
int ThreatCmp(Move a, Move b){
    if(a.score != b.score) return a.score > b.score;
    if(a.attack != b.attack) return a.attack > b.attack;
    if(a.row != b.row) return a.row < b.row;
    return a.col < b.col;
}

//插入排序，对传入的候选点按照分数进行排序
void SortThreat(Move moves[], int count){
    for(int i = 1; i < count; i++){
        Move current = moves[i];
        int j = i;
        while(j > 0 && ThreatCmp(current, moves[j - 1])){
            moves[j] = moves[j - 1];
            j--;
        }
        moves[j] = current;
    }
}

//负责试落子和撤销的操作
void ThreatPut(int row, int col, int side){
    int stone = side ? side : GetPiece(row, col);//判断落子还是撤销
    pos_key ^= zobrist[stone - 1][row * 16 + col];//更新zobrist键
    if(side) PlacePiece(row, col, side);//改棋盘
    else RemovePiece(row, col);
    if(pat_on){
        UpdatePat(row, col, side);
        pat_on = 1;
    }
}

//找出候选点，打分并排序
int ThreatGen(Move moves[], int side, int forbid, int level){
    int count = 0;
    if(level == five && pat_on && !model_cnt[side - 1][13]) return 0;//五连
    for(int r = 1; r <= 15; r++){
        unsigned bits = pat_on ? near_bits[r] : 0xfffeu;//优先领域搜索
        if(pat_on && level >= four){
            bits = level == five ? tact_bits[side - 1][r] : press_bits[side - 1][r];
        }
        while(bits){//选出候选点
            int c = TakeCol(&bits);
            if(GetPiece(r, c)) continue;
            int d = 0;
            while(d < 4 && PointPat(r, c, side, d) < level) d++;//快速筛选
            if(d == 4) continue;
            int value = MoveScore(r, c, side, forbid);//完整筛选
            if(value < (level == open_three ? 1000 : 10000)) continue;
            Move item;//加入候选点
            item.row = r;
            item.col = c;
            item.score = value;
            item.attack = value;
            item.defend = 0;
            moves[count] = item;
            count++;
        }
    }
    SortThreat(moves, count);//排序
    return count;
}

//尝试对方所有应手，只要有一种能破坏进攻就返回失败
int AllLose(SearchState *search, int side, int left, int threes, unsigned char layer[]){
    int other = 3 - side, forbid = search->forbid;
    Move attack[max_moves], reply[max_moves];
    if(ThreatGen(reply, other, forbid, five)) return 0;//五连
    int count = ThreatGen(attack, side, forbid, five);//可成五连的威胁点
    if(count){
        Move gain = attack[0];
        th_path[gain.row] |= 1u << gain.col;
        if(count > 1 && attack[1].attack == win_score){
            th_path[attack[1].row] |= 1u << attack[1].col;
            return 1;
        }
        if(MoveScore(gain.row, gain.col, other, forbid) == invalid_score) return 1;//检查落子合法性
        ThreatPut(gain.row, gain.col, other);//试落子
        int win = FindThreat(search, side, left, threes, NULL, layer);
        ThreatPut(gain.row, gain.col, 0);
        return win;
    }
    if(!threes || left <= 0 || TimeUp(search)) return 0;
    count = ThreatGen(attack, side, forbid, four);
    if(!count || attack[0].attack < 100000) return 0;//四连
    Move gain = attack[0];
    int replies = ThreatGen(reply, other, forbid, four);//寻找反击点
    ThreatPut(gain.row, gain.col, side);
    count = ThreatGen(attack, side, forbid, five);//试落子
    ThreatPut(gain.row, gain.col, 0);
    if(count < 2) return 0;
    unsigned cost[16] = {0};
    cost[gain.row] = 1u << gain.col;//整理候选点
    for(int i = 0; i < 2; i++) cost[attack[i].row] |= 1u << attack[i].col;
    for(int r = 1; r <= 15; r++) th_path[r] |= cost[r];
    for(int i = 0; i < replies; i++) cost[reply[i].row] |= 1u << reply[i].col;
    int distant = side == 1 && forbid == 1;
    for(int pass = 0; pass <= distant; pass++){//寻找对方应手
        for(int r = 1; r <= 15; r++){
            if(TimeUp(search)) return 0;
            unsigned bits = pass ? (0xfffeu & ~cost[r]) : cost[r];
            while(bits){
                int c = TakeCol(&bits);
                if(GetPiece(r, c)) continue;
                if(pass){//寻找较远距离的应手
                    int active = pat_on;
                    pat_on = 0;
                    PlacePiece(r, c, other);
                    int score = MoveScore(gain.row, gain.col, side, forbid);
                    RemovePiece(r, c);
                    pat_on = active;
                    if(score >= 100000) continue;
                }
                if(MoveScore(r, c, other, forbid) == invalid_score) continue;
                ThreatPut(r, c, other);
                int win = FindThreat(search, side, left, threes - 1, NULL, layer);
                ThreatPut(r, c, 0);
                if(!win) return 0;
            }
        }
    }
    return !TimeUp(search);//返回结果（是否寻找成功）
}

//威胁空间搜索主函数
int FindThreat(SearchState *search, int side, int left, int threes,
                      Move *first, unsigned char parent[]){
    if(left <= 0 || TimeUp(search)) return 0;//边界条件终止
    int budget = ((left * 32 + threes) * 4 + side) * 4 + search->forbid;
    if(link_on) budget += 65536;
    int index = (pos_key ^ (pos_key >> 32) ^ (budget * 251u)) & 65535;
    ThreatMiss *entry = &miss_tab[index];
    if(pat_on && entry->key == pos_key && entry->budget == budget) return 0;//调用增量缓存
    search->nodes++;
    Move moves[max_moves];
    int count = ThreatGen(moves, side, search->forbid, threes ? open_three : four);//产生候选点
    if(count && moves[0].attack != win_score && pat_on &&
       model_cnt[2 - side][13]){
        Move reply[max_moves];
        int wins = ThreatGen(reply, 3 - side, search->forbid, five);//优先堵五连
        if(wins){
            int n = 0;
            for(int i = 0; i < count && wins == 1; i++){
                if(moves[i].row == reply[0].row && moves[i].col == reply[0].col)
                    moves[n++] = moves[i];
            }
            count = n;
        }
    }
    unsigned char layer[256] = {0};//对候选点做排序和剪枝
    int keep = 0;
    for(int i = 0; i < count; i++){
        Move m = moves[i];
        int pos = m.row * 16 + m.col;
        int grade = m.attack >= 100000 ? 3 : force_val[side - 1][m.row][m.col] ? 2 : 1;
        layer[pos] = (unsigned char)grade;
        if(parent && grade > parent[pos]) m.score += 5000;
        else if(link_on && parent && m.attack < 50000 && !model_cnt[2 - side][13]) continue;
        if(link_on && grade == 1 && cell_val[side - 1][m.row][m.col].stage >= 7)
            m.score += 16000;
        moves[keep++] = m;
    }
    count = keep;
    if(parent || link_on) SortThreat(moves, count);
    if(link_on && parent && count > 2) count = 2;
    unsigned prev[16];//对候选点进行尝试，成立则记录，全部不成立则返回0
    memcpy(prev, th_path, sizeof prev);
    for(int i = 0; i < count; i++){
        if(TimeUp(search)) return 0;
        Move m = moves[i];
        ThreatPut(m.row, m.col, side);
        int win = m.attack == win_score || AllLose(search, side, left - 1, threes, layer);
        ThreatPut(m.row, m.col, 0);
        if(win && !TimeUp(search)){
            th_path[m.row] |= 1u << m.col;
            if(first) *first = m;
            return 1;
        }
        memcpy(th_path, prev, sizeof prev);
    }
    if(pat_on && !TimeUp(search)){//记录缓存
        entry->key = pos_key;
        entry->budget = budget;
    }
    return 0;
}

//FindThreat的入口封装，简化参数用
int ThreatWin(SearchState *search, int side, int left, int threes, Move *first){
    return FindThreat(search, side, left, threes, first, NULL);
}

//打开link_on，尝试更激进的搜索方式，即剪枝更多，深度更大
int LongAtk(SearchState *search, int side, Move *first){
    if(TimeUp(search)) return 0;
    link_on = 1;
    int win = ThreatWin(search, side, 14, 5, first);
    link_on = 0;
    return win;
}

//根着防守，主要防守连续冲四和活三的棋形
int CheckDef(SearchState *search, int side, Move moves[], int count, double end){
    Move start = {0};
    memset(th_path, 0, sizeof th_path);
    search->stopped = 0;
    double probe = search->deadline;
    search->deadline = (Now() + probe) / 2;
    //检测对方连续冲四
    int vcf = ThreatWin(search, 3 - side, 11, 0, &start);
    search->deadline = probe;//分配时间
    search->stopped = 0;
    if(!vcf && !ThreatWin(search, 3 - side, 6, 2, &start)) return count;//检测冲四+活三
    count = GenMoves(moves, side, search->forbid, 0, 1);//重新生成候选
    for(int i = 0; i < count; i++){
        Move *m = &moves[i];
        if(th_path[m->row] & (1u << m->col)) m->score += 1000000;//调整分数
        if(m->attack >= 10000) m->score += 1500000;
        if(m->row == start.row && m->col == start.col) m->score += 2000000;
    }
    SortThreat(moves, count);
    double share = (end - Now()) / 6;//分配时间
    //对候选点进行尝试
    for(int i = 0; i < count && Now() < end; i++){
        Move m = moves[i];
        search->stopped = 0;
        search->deadline = Now() + share;//试落子
        if(search->deadline > end) search->deadline = end;
        ThreatPut(m.row, m.col, side);
        int loses = ThreatWin(search, 3 - side, vcf ? 11 : 6, vcf ? 0 : 2, NULL);
        if(!loses && !search->stopped){
            loses = ThreatWin(search, 3 - side, vcf ? 6 : 11, vcf ? 2 : 0, NULL);
        }
        ThreatPut(m.row, m.col, 0);
        if(loses) ref_bits[m.row] |= 1u << m.col;
        else if(!search->stopped) def_bits[m.row] |= 1u << m.col;
    }
    return count;
}

// ==================== 主搜索 ====================

//置换表分数修正，排除层数影响
int GetHash(int score, int ply){
    if(score > mate_score - 1000) return score + ply;
    if(score < -mate_score + 1000) return score - ply;
    return score;
}

//写入置换表
void PutHash(unsigned long long key, int depth, int ply, int score, int bound, Move move){
    HashEntry *entry = &hash_tab[key & hash_mask];
    entry->key = key;
    entry->score = GetHash(score,ply);
    entry->depth = (short)(depth < -2 ? -2 : depth);
    entry->bound = (unsigned char)bound;
    entry->move = (unsigned char)((move.row - 1) * 15 + move.col - 1);//把二维坐标编码成一个字节
}

//对于落子和撤销，更新zobrist键，更新增量状态
void SearchPut(int row, int col, int player, unsigned long long st_key){
    PlacePiece(row,col,player);
    UpdatePat(row,col,player);
    pos_key = st_key ^ zobrist[player - 1][row * 16 + col] ^ (3ULL << 62);
}

void SearchUndo(int row, int col, unsigned long long st_key){
    RemovePiece(row,col);
    UpdatePat(row,col,0);
    pos_key = st_key;
}

//做搜索前准备，对一切需要传入的内容做初始化
void PrepRoot(int player, int forbid){
    InitTables();//初始化评分表
    rule = forbid;
    InitPat();//初始化增量状态
    pos_key = ((unsigned long long)player << 62) ^ ((unsigned long long)forbid << 60);//初始化zobrist键
    for(int row = 1; row <= 15; row++){
        for(int col = 1; col <= 15; col++){
            int stone = GetPiece(row,col);
            if(stone) pos_key ^= zobrist[stone - 1][row * 16 + col];
        }
    }
}

//结合了以上缓存和剪枝策略的alpha-beta搜索
int Search(SearchState *search, int player, int depth, int ply, int alpha, int beta){
    search->nodes++;
    if(TimeUp(search)) return 0;//时间控制
    if(model_cnt[player-1][13]) return mate_score - ply - 1;//五连
    if(model_cnt[2-player][13] >= 2) return -mate_score + ply + 2;//必输了已经
    if(depth <= 0){
        int value = PositionScore(player,ply);//给出静态分数
        if(ply + 2 <= max_ply &&//做一次小型VCF
           (model_cnt[player-1][11] || model_cnt[player-1][12])){
            pat_on = 1;
            Move attack = {0};
            int win = ThreatWin(search,player,8,0,&attack);
            pat_on = 0;
            if(win && !search->stopped) return mate_score - ply - 8;
        }
        return value;
    }

    unsigned long long key = pos_key;//查置换表
    HashEntry *slot = &hash_tab[key & hash_mask];
    int hash_mv = -1;
    if(slot->key == key && slot->bound){
        int score = slot->score;
        if(score > mate_score - 1000) score -= ply;
        else if(score < -mate_score + 1000) score += ply;
        if(slot->depth >= depth){
            if(slot->bound == 1) return score;//如果置换表深度比较高且分数有效的话可以直接采用分数
            if(slot->bound == 2 && score <= alpha) return score;
            if(slot->bound == 3 && score >= beta) return score;
        }
        hash_mv = slot->move;
    }

    Move moves[max_moves];//生成候选走法
    pat_on = 1;
    int count = GenMoves(moves,player,search->forbid,1,0);
    pat_on = 0;
    if(count == 0) return stone_cnt == 225 ? 0 : -mate_score + ply;//无合法走法说明和棋

    int blocks = 0;
    for(int i = 0; i < count; i++){
        if(moves[i].defend == win_score) moves[blocks++] = moves[i];
    }

    if(blocks) count = blocks;//对手有五连需要立即防守
    else if(model_cnt[2-player][13]) return -mate_score + ply + 2;

    //置换表给出的最佳走法优先搜索
    if(hash_mv >= 0){
        for(int i = 0; i < count; i++){
            if((moves[i].row - 1) * 15 + moves[i].col - 1 == hash_mv){
                Move t = moves[0]; moves[0] = moves[i]; moves[i] = t;
                break;
            }
        }
    }
    //限制内部节点分支宽度
    if(count > search_width) count = search_width;
    //开始进行逐个搜索
    int old_a = alpha;
    int best = -infinity;
    Move best_mv = moves[0];
    history[ply] = board_val;
    for(int i = 0; i < count; i++){
        Move m = moves[i];
        unsigned long long st_key = pos_key;
        SearchPut(m.row,m.col,player,st_key);
        int score;
        //PVS搜索窗口
        if(i == 0)
            score = -Search(search,3-player,depth-1,ply+1,-beta,-alpha);//递归搜索
        else{
            score = -Search(search,3-player,depth-1,ply+1,-alpha-1,-alpha);
            if(score > alpha && score < beta)
                score = -Search(search,3-player,depth-1,ply+1,-beta,-alpha);
        }
        SearchUndo(m.row,m.col,st_key);//撤销试落子
        if(search->stopped) return 0;//超时立刻退出
        if(score > best){
            best = score;
            best_mv = m;
        }//更新最佳值
        if(score > alpha) alpha = score;
        if(alpha >= beta) break;
    }
    int bound = best <= old_a ? 2 : (best >= beta ? 3 : 1);//写入置换表
    PutHash(key,depth,ply,best,bound,best_mv);
    return best;//返回的是当前局面的分数
}

//根节点思考，会给出最终的落子选点
int Root(int player, int forbid, double seconds, Result *result){
    if(!result || (player != 1 && player != 2) || (forbid != 1 && forbid != 2) || seconds <= 0) return 0;
    result->row = 0;
    result->col = 0;
    result->score = 0;
    result->depth = 0;
    result->nodes = 0;
    result->seconds = 0;
    double start = Now();
    PrepRoot(player,forbid);//初始化
    Move moves[max_moves];
    pat_on = 1;
    int count = GenMoves(moves,player,forbid,1,0);//生成候选走法
    pat_on = 0;
    if(count <= 0) return 0;
    if(moves[0].attack == win_score){//有五连走五连
        result->row = moves[0].row;
        result->col = moves[0].col;
        result->score = moves[0].attack;
        result->seconds = Now() - start;
        return 1;
    }
    int blocks = 0;
    for(int i = 0; i < count; i++){//防五连
        if(moves[i].defend == win_score) moves[blocks++] = moves[i];
    }
    if(blocks) count = blocks;
    int direct = blocks > 0;
    unsigned long tss_nodes = 0;
    //先做有界威胁搜索
    if(!direct && count > 1 && seconds >= 0.10){
        memset(th_path,0,sizeof th_path);
        memset(ref_bits,0,sizeof ref_bits);
        memset(def_bits,0,sizeof def_bits);
        link_on = 0;
        SearchState tss = {start + seconds * 0.07,0,0,forbid};
        Move win_mv = {0};
        pat_on = 1;
        //依次尝试直接VCF、长路线威胁和VCT，最后检查防守
        int found = ThreatWin(&tss,player,11,0,&win_mv);
        if(!found){
            tss.stopped = 0;
            tss.deadline = start + seconds * 0.12;//分配思考时间
            found = LongAtk(&tss,player,&win_mv);
            if(!found){
                tss.stopped = 0;
                tss.deadline = start + seconds * 0.22;
                found = ThreatWin(&tss,player,7,3,&win_mv);
            }
        }
        if(!found){//防守
            tss.stopped = 0;
            tss.deadline = start + seconds * 0.30;
            count = CheckDef(&tss,player,moves,count,start + seconds * 0.45);
            int kept = 0;
            for(int i = 0; i < count; i++){
                Move m = moves[i];
                int bit = 1 << m.col;
                if(ref_bits[m.row] & bit) continue;
                if(def_bits[m.row] & bit) m.score += 500000;//重新排一遍候选点
                moves[kept++] = m;
            }
            if(kept > 0) count = kept;
            SortThreat(moves,count);
        }
        tss_nodes = tss.nodes;
        pat_on = 0;
        if(found){
            result->row = win_mv.row;
            result->col = win_mv.col;
            result->score = mate_score;
            result->depth = 0;
            result->nodes = tss.nodes;
            result->seconds = Now() - start;
            return 1;//如果有找到就直接返回
        }
    }
    if(count > root_width) count = root_width;//根节点数目限制
    if(count == 1){
        result->row = moves[0].row;
        result->col = moves[0].col;
        result->score = moves[0].score;
        result->seconds = Now() - start;
        return 1;
    }

    //正式开始alpha-beta搜索
    memset(hash_tab,0,sizeof hash_tab);//初始化
    SearchState search = {start + seconds,0,0,forbid};
    history[0] = board_val;
    Move best = moves[0];
    int best_v = 0;
    int done_d = 0;

    //开始进行迭代加深
    for(int depth = 1; depth <= max_depth; depth++){
        if(done_d > 0){
            for(int i = 0; i < count; i++){
                if(moves[i].row == best.row && moves[i].col == best.col){
                    Move t = moves[0]; moves[0] = moves[i]; moves[i] = t;
                    break;//对候选点按照分数重新排序，分数最高的优先搜索
                }
            }
        }
        int alpha = -infinity;
        int beta = infinity;
        int iter_v = -infinity;
        Move iter_mv = moves[0];
        for(int i = 0; i < count; i++){//进行逐个搜索
            Move m = moves[i];
            unsigned long long st_key = pos_key;
            SearchPut(m.row,m.col,player,st_key);//试落子
            int score = -Search(&search,3-player,depth-1,1,-beta,-alpha);
            SearchUndo(m.row,m.col,st_key);
            if(search.stopped) break;
            if(score > iter_v){//更新最佳选点
                iter_v = score;
                iter_mv = m;
            }
            if(score > alpha) alpha = score;
        }
        if(search.stopped) break;
        best = iter_mv;
        best_v = iter_v;
        done_d = depth;
        if(best_v >= mate_score - 1000) break;
        if(Now() >= search.deadline) break;
    }

    result->row = best.row;//返回得到的结果
    result->col = best.col;
    result->score = best_v;
    result->depth = done_d;
    result->nodes = search.nodes + tss_nodes;
    result->seconds = Now() - start;
    return 1;
}

//AI思考接口
int Think(int player, int forbid, double seconds, Result *result){
    return Root(player,forbid,seconds,result);
}

