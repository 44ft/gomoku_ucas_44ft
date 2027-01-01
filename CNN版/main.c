#include "board.h"
#include "game.h"
#include "main.h"
#include "ai.h"
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

void GameStart();
void Settings();
void Help();

int mode = 1;       //1为同屏对战，2为人机对战
int forbid = 2;     //初始默认玩家对战，无禁手
int player;
int row_now;
int col_now;
char input[100];

//对非ai部分的改动较少，主要是做了一部分优化，减少了之前很恶心的写法

void read()
{
    if (fgets(input, sizeof(input), stdin) == NULL) exit(0);
    if (strchr(input, '\n') == NULL && strlen(input) == sizeof(input) - 1) {
        int ch;
        while ((ch = getchar()) != '\n' && ch != EOF) {}
        input[0] = '\0';
        return;
    }
    input[strcspn(input, "\n")] = '\0';
}

int getcoord(int *row, int *col)
{
    char number;
    int line;

    if (!(strlen(input) == 2 || strlen(input) == 3)) return 0;
    if (input[1] < '0' || input[1] > '9') return 0;
    if (input[2] != '\0' && (input[2] < '0' || input[2] > '9')) return 0;
    if (sscanf(input, "%c%d", &number, &line) != 2) return 0;
    *row = 16 - line;//输入和坐标呈互补关系，我的处理是直接在这里将其改成坐标
    if (*row < 1 || *row > 15) return 0;
    if (number >= 'a' && number <= 'o') *col = number - 'a' + 1;//类型转换
    else if (number >= 'A' && number <= 'O') *col = number - 'A' + 1;
    else return 0;
    return 1;
}
//将输入拆解为坐标。期中前写在游戏主函数中，现在独立出来。
//注意期中时曾经提到过输入有bug，现在已经完全修复了

void ai_info(int row, int col, double seconds, double total, int turns)
{
    printf("机器落子：%c%d，本步用时：%.2f秒，平均用时：%.2f秒\n",
           'A' + col - 1, 16 - row, seconds, total / turns);
}
//显示机器落子的坐标和用时

void GameStart(){//进入游戏
    int choose_player = 1;  //选择黑白
    int ai_turns = 0;
    int ai_row = 0, ai_col = 0;
    double last_time = 0, total_time = 0, think_start = 0;

    InitBoard();
    row_now = 0;
    col_now = 0;
    system("cls");
    player = 1;

    if (mode == 2) {//AI模式下选择黑白
        printf("执黑请输入1，执白请输入2");
        read();
        if (!((input[0] == '1' || input[0] == '2') && input[1] == '\0')) {
            printf("输入非法，按任意键返回");
            system("pause");
            return;
        }
        choose_player = input[0] - '0';
        printf("已选择%s\n", choose_player == 1 ? "执黑" : "执白");//新增了选择后的提示
    }

    while (1) {
        int row, col;

        system("cls");
        if (mode == 1 || (mode == 2 && player == choose_player)) {
            PrintBoard();//画棋盘
            if (mode == 2 && ai_turns > 0)
                ai_info(ai_row, ai_col, last_time, total_time, ai_turns);//显示机器上一步的落子信息
            printf("轮到%s落子", player == 1 ? "黑棋" : "白棋");
            printf("请输入坐标\n若回到菜单请输入menu\n");
            read();
            if (strcmp(input, "menu") == 0) return;//处理特殊输入
            if (!getcoord(&row, &col) || GetPiece(row, col) != 0) {
                printf("输入非法，输入任意键以重新输入");
                system("pause");
                continue;
            }
            PlacePiece(row, col, player);//落子
            row_now = row;
            col_now = col;//这里的功能是后加的，所以额外用了一个extern变量来完成
        } else if (mode == 2) {//AI模式，轮到机器落子
            AiResult result;

            PrintBoard();
            printf("机器正在思考...\n");
            fflush(stdout);
            think_start = AiNow();
            if (!AiParallelThink(player, forbid, 13.5, &result)) {
                if (ifdraw()) printf("游戏结束，平局\n");
                else printf("机器没有合法落点，游戏结束，%s胜利\n",
                            player == 1 ? "白棋" : "黑棋");
                system("pause");
                return;
            }
            row = result.row;
            col = result.col;
            PlacePiece(row, col, player);
            row_now = row;
            col_now = col;
            ai_row = row;
            ai_col = col;
            ai_turns++;
        } else {
            return;
        }

        if (mode == 2) {//显示本次落子后的计时
            system("cls");
            PrintBoard();
            if (player != choose_player) {
                last_time = AiNow() - think_start;
                total_time += last_time;
            }
            if (ai_turns > 0)
                ai_info(ai_row, ai_col, last_time, total_time, ai_turns);
        }

        if (ifsuccess(row, col, player)) {//判断胜负，这里是判断是否成五子
            system("cls");
            PrintBoard();
            if (mode == 2 && ai_turns > 0)
                ai_info(ai_row, ai_col, last_time, total_time, ai_turns);
            if (player == 1) {
                if (forbid == 2 || ForbidLong(row, col) == 0)//无禁手
                    printf("游戏结束，黑棋胜利\n");
                else
                    printf("禁手判负，白棋胜利\n");
            } else {
                printf("游戏结束，白棋胜利\n");
            }
            printf("输入任意键返回\n");
            system("pause");
            return;
        }

        if (forbid == 1 && player == 1 && ifforbid(row, col) == 1) {
            printf("禁手判负，白棋胜利\n");
            printf("输入任意键返回\n");
            system("pause");
            return;
        }

        if (ifdraw() == 1) {//平局判定，最后判定
            printf("游戏结束，平局\n");
            printf("输入任意键返回\n");
            system("pause");
            return;
        }
        player = (player == 1) ? 2 : 1;//切换此时的玩家，用于识别黑白棋
    }
}

void Settings(){//进入菜单
    system("cls");
    printf("  模式                    \n"
           "  1. 同屏对战模式                    \n"
           "  2. ai模式                    \n"
           "请选择数字：\n");
    read();
    if (strcmp(input, "1") == 0) mode = 1;
    else if (strcmp(input, "2") == 0) mode = 2;
    else {
        printf("输入非法，按任意键返回\n");
        system("pause");
        return;
    }//常规的模式选择过程

    printf("\n  是否启用禁手                    \n"
           "  1. 是                    \n"
           "  2. 否                    \n"
           "请选择数字：\n");
    read();
    if (strcmp(input, "1") == 0) forbid = 1;
    else if (strcmp(input, "2") == 0) forbid = 2;
    else {
        printf("输入非法，按任意键返回\n");
        system("pause");
        return;
    }//常规的模式选择过程
}

void Help(){//进入帮助
    system("cls");
    printf("该程序为作者2026秋季学期C语言程序设计课程大作业\n");
    printf("注意禁手情况下下禁手会直接判负，禁手包括三三禁手、四四禁手、长连禁手\n");
    printf("默认为同屏对战模式，不开启禁手\n");
    printf("输入规范：\n");
    printf("如有提示请按提示输入");
    printf("对于坐标，请输入（横坐标纵坐标），如（a1），其它的任何输入都将被认为是非法输入");
    printf("\n");
    printf("按任意键返回\n");
    system("pause");
}

int main(int argc, char *argv[]){
    if(argc > 8 && strcmp(argv[1], "--aiw") == 0) return AiWorkerMain(argc, argv);
    system("chcp 65001 > nul");//防乱码
    system("color 70");//改背景为白色
    while (1) {
        system("cls");//清屏
        printf("================================\n"
               "        欢迎来到 五子棋          \n"
               "================================\n"
               "  1. 开始游戏                    \n"
               "  2. 游戏设置                    \n"
               "  3. 游戏帮助                    \n"
               "================================\n"
               "输入数字（1/2/3）以继续\n");
        //显示初始菜单
        read();
        if (strcmp(input, "1") == 0) GameStart();
        else if (strcmp(input, "2") == 0) Settings();
        else if (strcmp(input, "3") == 0) Help();
        else {
            printf("输入非法，输入任意键返回");
            system("pause");
        }
        //根据输入的结果，分别进入菜单中1，2，3的内容
    }
}
