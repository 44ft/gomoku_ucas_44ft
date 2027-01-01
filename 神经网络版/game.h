#ifndef GAME_H
#define GAME_H

int ifsuccess(int row, int col, int player);
int ifdraw();
int ifforbid(int row, int col);
int GetPiece(int row, int col);
int ForbidLong(int row, int col);

#endif
