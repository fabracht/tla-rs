---- MODULE MSXExt ----
EXTENDS MSXBase
Copy == INSTANCE MSXBase WITH K <- 2
UseExt == Op
UseCopy == Copy!Op
UseExtNum == Num
UseCopyNum == Copy!Num
====
