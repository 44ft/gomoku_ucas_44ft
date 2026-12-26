#include <stdio.h>
#include <string.h>
#include "board.h"
#include "game.h"
#include "main.h"


int board[16][16];//棋盘，这里之前处理的时候遇到了严重的乱码问题，和棋子符号的长度有关；现在改用数字保存，0为空，1为黑，2为白


char *BoardMark(int row, int col){//显示的时候把棋子数字和边框位置换成对应的符号
    if(board[row][col] == 1) return "●";
    if(board[row][col] == 2) return "○";
    if(row == 1){
        if(col == 1) return "┌";
        if(col == 15) return "┐";
        return "┬";
    }
    if(row == 15){
        if(col == 1) return "└";
        if(col == 15) return "┘";
        return "┴";
    }
    if(col == 1) return "├";
    if(col == 15) return "┤";
    return "┼";
}


void InitBoard(){//初始化棋盘，把所有位置都清空
    memset(board, 0, sizeof board);
}
//初始化棋盘,每个位置都变成空位


void PrintBoard(){
    for(int i = 1; i <= 15; i++){
        printf("%2d ", 16 - i);//画坐标
        for(int j = 1; j < 15; j++){
            if(i == row_now && j == col_now) printf("%s", GetPiece(i, j) == 1 ? "▲" : "△");//标记目前落子的位置
            else printf("%s", BoardMark(i, j));
            printf("─");
            /*
            if(GetPiece(i, j) == 0 && GetPiece(i, j + 1) == 0){
                printf("─");//这里是为了让棋盘更加美观
            }
            if(GetPiece(i, j) == 0 && GetPiece(i, j + 1) != 0){
                printf(" ");
            }
            */
            //这里不同电脑会有不同的情况，可能产生错位的问题。同时，由于棋子大小的问题也会导致有些线条在不同电脑上表现形式不同。
            //如果出现错位问题，一个应急的处理方法是注释掉两个if，并启用现在被注释的printf。这样可以尽量保证棋盘是正方形。
            //我的提交版本按照我本人的电脑正常运行的版本来设置
        }
        if(i == row_now && col_now == 15) printf("%s", GetPiece(i, 15) == 1 ? "▲" : "△");
        else printf("%s", BoardMark(i, 15));
        printf("\n");
    }
    printf("  ");
    for(int i = 0; i < 15; i++) printf(" %c", 'A' + i);//画坐标
    printf("\n");
}
//画棋盘，注意这里的" "和"-"用于占位，保证棋盘的美观。不确定在不同的电脑上是否产生相同的效果


void PlacePiece(int row, int col, int player){//row为纵，col为横
    if(row < 1 || row > 15 || col < 1 || col > 15) return;
    if(player == 1 || player == 2) board[row][col] = player;
}
//放置棋子，分黑白


void RemovePiece(int row, int col){//把指定位置的棋子拿走，AI试落子之后恢复棋盘用
    if(row < 1 || row > 15 || col < 1 || col > 15) return;
    board[row][col] = 0;
}
//移除棋子
