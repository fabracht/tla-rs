---- MODULE LetInstLib ----
EXTENDS Naturals
Foo(n) == LET G == INSTANCE LetInstInner WITH c <- n IN G!A
Bar == LET G == INSTANCE LetInstInner WITH c <- 5 IN G!A
====
