#ifndef BOARD_H
#define BOARD_H

extern int board[16][16];

// 声明棋盘相关函数
void InitBoard();
void PrintBoard();
void PlacePiece(int row, int col, int player);
void RemovePiece(int row, int col);//AI试落子之后把棋子拿走

#endif
