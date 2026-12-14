---- MODULE LetModLibA ----
EXTENDS Naturals
CONSTANT K
FooA == LET G == INSTANCE LetModInner WITH c <- K IN G!A
====
