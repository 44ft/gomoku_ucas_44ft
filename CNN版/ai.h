#ifndef ai_h
#define ai_h

#define ai_max_moves 225//棋盘最多可能有225个候选点
#define ai_score_win 1000000//成五的分数
#define ai_score_invalid (-1000000)//非法点或禁手点的分数

//一个候选走法的信息
typedef struct {
    int row;
    int col;
    int score;
    int attack;
    int defend;
    int forcing;
} AiMove;

//AI思考之后返回的结果
typedef struct {
    int row;
    int col;
    int score;
    int depth;
    unsigned long nodes;
    double seconds;
} AiResult;

//AI相关函数声明
void AiInit();
int AiMoveScore(int row, int col, int player, int forbid);
int AiGenerateMoves(AiMove moves[ai_max_moves], int player, int forbid);
double AiNow();
int AiThink(int player, int forbid, double seconds, AiResult *result);
int AiParallelThink(int player, int forbid, double seconds, AiResult *result);
int AiWorkerMain(int argc, char **argv);

#endif
