# CNN 版（实验版）

在神经网络版的基础上加入根节点 CNN 策略网络：

- 输入为 15×15×3 的黑棋、白棋、当前行棋方三个平面
- 5 层卷积，输出 15×15 的落子 logits
- BatchNorm 已折叠进卷积层，便于 C 语言推理
- 只在根节点对候选走法排序，内部搜索节点保持原有逻辑

这是实验性版本，不是课程提交版本。它对神经网络版做过小样本对照测试，但没有战胜第一名的版本。

## 编译

在 Windows 下使用 GCC：

```powershell
gcc -std=c99 -Wall -Wextra -O3 -o Gomoku.exe main.c board.c game.c ai.c
```

`Makefile` 也提供了相同的构建配置。

## 运行

```powershell
.\Gomoku.exe
```
