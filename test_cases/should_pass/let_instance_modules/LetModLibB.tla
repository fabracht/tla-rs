---- MODULE LetModLibB ----
EXTENDS Naturals
FooB == LET G == INSTANCE LetModInner WITH c <- 42 IN G!A
====
