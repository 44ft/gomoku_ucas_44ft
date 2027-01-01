# 神经网络版（实验版）

以神经网络最终版的搜索框架为基础，将评估网络替换为用 Rapfi 自对弈数据训练的 27 维输入、32 个隐藏单元的价值网络，并保留根节点并行搜索。

这是实验性版本，不是课程提交版本。开发时间和测试次数都比较有限，未能在对局中超过第一名的版本。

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
