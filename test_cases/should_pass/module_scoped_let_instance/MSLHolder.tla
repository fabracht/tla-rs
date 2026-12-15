---- MODULE MSLHolder ----
UseLet == LET L == INSTANCE MSLInner WITH K <- 0 IN L!Op
UseLetInner == LET L == INSTANCE MSLInner WITH K <- 2 IN L!UseInner
====
