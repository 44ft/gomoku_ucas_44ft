#ifndef gomoku_h
#define gomoku_h

#define max_moves 225//棋盘最多可能有225个候选点
#define win_score 1000000//成五的分数
#define invalid_score (-1000000)//非法点或禁手点的分数

//一个候选走法的信息
typedef struct {
    int row;
    int col;
    int score;
    int attack;
    int defend;
} Move;

//AI思考之后返回的结果
typedef struct {
    int row;
    int col;
    int score;
    int depth;
    unsigned long nodes;
    double seconds;
} Result;

//AI相关函数声明
void InitTables();
int MoveScore(int row, int col, int player, int forbid);
double Now();
int Think(int player, int forbid, double seconds, Result *result);

#endif
