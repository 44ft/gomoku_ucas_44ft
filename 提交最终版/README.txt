本五子棋项目用于2026年秋季学期的C语言程序设计课程。
项目包含以下文件：main.c main.h board.c board.h game.c game.h ai.c ai.h Makefile
其中，main负责主循环、菜单和输入处理，board负责棋盘、棋子的绘制，game负责胜负、和棋和禁手判断，ai负责机器落子。
包含同屏对战、人机对战和可选的禁手模式，人机模式下可选择执黑或执白。默认为同屏对战模式，不开启禁手。
同屏模式和人机模式均支持返回菜单，机器落子后会显示本步用时和本局平均用时。
具体内容请看我的注释。

运行方法：
在文件夹路径打开终端，输入命令
gcc -std=c99 -Wall -Wextra -O2 -o Gomoku.exe main.c board.c game.c ai.c
运行编译产生的Gomoku.exe即可。
也可以使用Makefile：直接输入make编译，make run运行，make clean清理。

操作说明：
按照游戏内说明进行键盘输入即可。坐标输入如H8、a1，输入menu可返回菜单。请勿故意输入过长字符串。

修复了期中出现全部的已知问题。

以下是对于ai部分的设计介绍：
AI 使用棋型评估、增量更新和博弈树搜索。评估阶段通过预计算棋型表，识别单点四个方向上的二、三、活三、冲四、活四、五连等棋型，再综合进攻分、防守分和整体威胁分布计算局面评分。候选点采用邻域搜索生成，只考虑现有棋子附近两格内的空点，若无候选点则扩大搜索范围。随后按分数对候选点进行排序，选择计算得到的最优点。

搜索采用迭代加深的 Alpha-Beta 剪枝和 PVS 零窗口试探，并用 Zobrist 哈希与置换表缓存局面、分数和最佳走法；根节点先做有限深度的威胁搜索和防守验证，优先处理强制取胜与强制防守，再进入主搜索。黑棋禁手在候选点阶段预先筛选，并结合真实棋盘复核长连禁手；搜索受时间上限控制，超时后保留上一层结果，使单步思考时间不超过 15 秒。

需要额外提及的是，这个版本并非我迭代出的最强版本。借助ai，曾经实现了一版含神经网络与自动化调参的更强的版本，相对于目前版本有百分之六十到八十的胜率。在最强版本中，棋力发挥最为明显。当前版本的某些算法其实并不能充分发挥棋力，我个人推测为评估函数导致的限制。可惜的是，理解神经网络版本过于困难，从学术诚信角度考虑，我仅会提交目前的简化版本。

检索涉及到的全部资料：
Rapfi — https://github.com/dhbloo/rapfi ，GPL-3.0
Wine-engine — https://github.com/yytdfc/wine-engine
usercjh123/Renju-UCAS-C-programming — https://github.com/usercjh123/Renju-UCAS-C-programming
Psi215/FiveChess — https://github.com/Psi215/FiveChess
LucasLan666666/Gomoku — https://github.com/LucasLan666666/Gomoku
YiDingg/Gomoku — https://github.com/YiDingg/Gomoku
XuShuwenn/Gobang-Game — https://github.com/XuShuwenn/Gobang-Game
r3oft/Gobang_Ai
stardripping/gomoku-renju-ai
其中，主要参考的资料为rapfi和wine-engine，其余的未提供较多思路。