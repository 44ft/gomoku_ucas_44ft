#include "board.h"
#include "game.h"
//预处理

const int game_dx[4] = {0, 1, 1, 1};
const int game_dy[4] = {1, 0, 1, -1};//四个方向的坐标信息,由于每次都会检测一整行所以不是八个方向

int forbid33(int row, int col);
int forbid44(int row, int col);
int ForbidLong(int row, int col);
int find4(int row, int col, int dx, int dy);
int live3(int row, int col, int dx, int dy);
int live4(int row, int col, int dx, int dy);
//函数声明

int GetPiece(int row, int col){
    if(row < 1 || row > 15 || col < 1 || col > 15) return -1;
    return board[row][col];
}
//判断某位置上的棋子类型

int length(int row, int col, int player, int dx, int dy){
    int cnt = 1;
    for(int sign = -1; sign <= 1; sign += 2){
        for(int i = 1; i <= 5; i++){
            int r = row + sign * i * dx;
            int c = col + sign * i * dy;
            if(r < 1 || r > 15 || c < 1 || c > 15) break;
            if(GetPiece(r, c) != player) break;
            cnt++;
        }
    }
    return cnt;
}
//判断目前最大的长度，由规则最大只需数六个即可，一次调用只数一个方向

int ifsuccess(int row, int col, int player){
    for(int i = 0; i < 4; i++){
        if(length(row, col, player, game_dx[i], game_dy[i]) >= 5) return 1;
    }
    return 0;
}
//胜负判断，不考虑禁手

int ifdraw(){
    for(int i = 1; i <= 15; i++){
        for(int j = 1; j <= 15; j++){
            if(GetPiece(i, j) == 0) return 0;
        }
    }
    return 1;
}
//判断平局，判断是否全部有棋子

int ifforbid(int row, int col){
    if(ForbidLong(row, col) == 1) return 1;
    else if(forbid44(row, col) >= 2) return 1;
    else if(forbid33(row, col) >= 2) return 1;
    else return 0;
}
//禁手判断，禁手分成三三禁手，四四禁手，长连禁手进行判断
//由于这里判定条件比较宽松，所以无需考虑四四禁手在三三禁手的判断中是什么表现之类的情况
//先判44，后判33，可以减少一些运算量

int ForbidLong(int row, int col){
    int dx[4] = {0,1,1,1};
    int dy[4] = {1,0,1,-1};
    int flag1 = 0;
    int flag2 = 0;
    int player =1;
    for(int i = 0; i < 4; i++){
        if(length(row,col,player,dx[i],dy[i]) > 5) flag1 = 1;
        if(length(row,col,player,dx[i],dy[i]) == 5) flag2 = 1;//如果连成五个仍然判定胜利
    }
    if(flag1 == 1 && flag2 == 0) return 1;
    return 0;
}
//长连禁手

int find4(int row, int col, int dx, int dy){//这是三三禁手的辅助函数，用于判断有几个活四
    int cnt = 0;
    for(int i = 0; i < 6; i++){
        if((row + (-5 + i) * dx) >= 1 && (row + (-5 + i) * dx) <= 15 && (col + (-5 + i) * dy) >= 1 && (col + (-5 + i) * dy) <= 15 && (row + i * dx) >= 1 && (row + i * dx) <= 15 && (col + i * dy) >= 1 && (col + i * dy) <= 15 &&
        GetPiece(row + (-5 + i) * dx, col + (-5 + i) * dy) == 0 &&
        GetPiece(row + (-4 + i) * dx, col + (-4 + i) * dy) == 1 &&
        GetPiece(row + (-3 + i) * dx, col + (-3 + i) * dy) == 1 &&
        GetPiece(row + (-2 + i) * dx, col + (-2 + i) * dy) == 1 &&
        GetPiece(row + (-1 + i) * dx, col + (-1 + i) * dy) == 1 &&
        GetPiece(row + i * dx, col + i * dy) == 0
        ) {
            if(length(row + (-5 + i) * dx, col + (-5 + i) * dy, 1, dx, dy) == 5 &&
            length(row + i * dx, col + i * dy, 1, dx, dy) == 5){
                cnt += 1;
            }
        }
    }
    return cnt;
}


int live3(int row, int col, int dx, int dy){//三三禁手，这里按照无四四禁手无长连禁手做判断，采用试落子，判断是否形成活四的思路判断活三数量
    int cnt = 0;
    int TmpRow;
    int TmpCol;
    int TmpPiece;
    int flag1 = 0;
    int flag2 = 0;
    int flag3 = 0;
    for(int i = 0; i < 3; i++){
        if(((row + (i + 1) * dx ) >= 1 && (row + (i + 1) * dx ) <= 15 && (col + (i + 1) * dy ) >= 1 && (col + (i + 1) * dy) <= 15)
        &&
        GetPiece(row + i * dx,col + i * dy) == 1 && GetPiece(row + (i + 1) * dx,col + (i + 1) * dy) == 0
        ){
            TmpPiece = board[row + (i + 1) * dx][col + (i + 1) * dy];
            TmpRow = row + (i + 1) * dx;
            TmpCol = col + (i + 1) * dy;
            board[row + (i + 1) * dx][col + (i + 1) * dy] = 1;
            flag1 = 1;
            if(find4(row, col, dx, dy) != 0){//递归检查复杂禁手
                if(ifsuccess(TmpRow, TmpCol, 1) == 1){
                    if(ForbidLong(TmpRow, TmpCol) == 0) break;
                }
                else if(ifforbid(TmpRow, TmpCol) == 0){
                    break;
                }
            }
            board[TmpRow][TmpCol] = TmpPiece;
            flag1 = 0;//如果有试落子的话最后会恢复
        }
    }
    if(flag1 == 1 && find4(row, col, dx, dy) != 0){
        cnt += 1;
        flag3 = 1;//同一行只应该有一个活三，如果flag3 == 1那么就不会向另一个方向检查了
    }
    if(flag1 == 1) board[TmpRow][TmpCol] = TmpPiece;
    //另一个方向做检索，两段代码基本是完全相同的
    if(flag3 == 0){
    for(int i = 0; i < 3; i++){
        if(((row - (i + 1) * dx ) >= 1 && (row - (i + 1) * dx ) <= 15 && (col - (i + 1) * dy ) >= 1 && (col - (i + 1) * dy) <= 15)
        &&
        GetPiece(row - i * dx,col - i * dy) == 1 && GetPiece(row - (i + 1) * dx,col - (i + 1) * dy) == 0
        ){
                TmpPiece = board[row - (i + 1) * dx][col - (i + 1) * dy];
                TmpRow = row - (i + 1) * dx;
                TmpCol = col - (i + 1) * dy;
                board[row - (i + 1) * dx][col - (i + 1) * dy] = 1;
                flag2 = 1;
                if(find4(row, col, dx, dy) != 0){
                    if(ifsuccess(TmpRow, TmpCol, 1) == 1){
                        if(ForbidLong(TmpRow, TmpCol) == 0) break;
                    }
                    else if(ifforbid(TmpRow, TmpCol) == 0){
                        break;
                    }
                }
                board[TmpRow][TmpCol] = TmpPiece;
                flag2 = 0;
        }
    }
    if(flag2 == 1 && find4(row, col, dx, dy) != 0) cnt += 1;
    if(flag2 == 1) board[TmpRow][TmpCol] = TmpPiece;
    }
    return cnt;
}

int live4(int row, int col, int dx, int dy){//对四四禁手进行了修改，使逻辑更简单
    int cnt = 0;
    int FourKey[8];//最多试8个空点，记录各个四的黑子位置编码
    if(row < 1 || row > 15 || col < 1 || col > 15 || GetPiece(row,col) != 1) return 0;
    for(int i = -4; i <= 4; i++){
        int TmpRow = row + i * dx;
        int TmpCol = col + i * dy;
        if(TmpRow < 1 || TmpRow > 15 || TmpCol < 1 || TmpCol > 15) continue;
        if(GetPiece(TmpRow,TmpCol) != 0) continue;
        int TmpPiece = board[TmpRow][TmpCol];
        board[TmpRow][TmpCol] = 1;//试补一枚黑子
        if(length(TmpRow,TmpCol,1,dx,dy) == 5){//恰好成五，不能把长连当作四的成五点
            int start = i;//找到这段五连相对原落子点的起点
            for(int j = 1; j <= 4; j++){
                int x = TmpRow - j * dx;
                int y = TmpCol - j * dy;
                if(x < 1 || x > 15 || y < 1 || y > 15) break;
                if(GetPiece(x,y) != 1) break;
                start--;
            }
            if(start <= 0 && start + 4 >= 0){//这段五连必须包含原落子，排除旁边无关的四
                int key = 0;
                for(int j = start; j <= start + 4; j++){
                    if(j != i) key |= 1 << (j + 4);
                }//偏移-4到4对应第0到8位，跳过试补点后只标记原来的四枚黑子
                int flag = 0;
                for(int j = 0; j < cnt; j++){
                    if(FourKey[j] == key) flag = 1;
                }
                if(flag == 0){
                    FourKey[cnt] = key;
                    cnt++;
                }
            }
        }
        board[TmpRow][TmpCol] = TmpPiece;//每次试落后立即恢复
    }
    return cnt;
}

int forbid44(int row,int col){
    int dx[4] = {0,1,1,1};
    int dy[4] = {1,0,1,-1};
    int cnt = 0;
    for(int i = 0; i < 4; i++){
        cnt += live4(row,col,dx[i],dy[i]);
    }
    return cnt;

}

int forbid33(int row, int col){
    int dx[4] = {0,1,1,1};
    int dy[4] = {1,0,1,-1};
    int cnt = 0;
    for(int i = 0; i < 4; i++){
        cnt += live3(row,col,dx[i],dy[i]);
    }
    return cnt;
}