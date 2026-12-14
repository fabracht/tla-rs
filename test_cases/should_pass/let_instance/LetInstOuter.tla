---- MODULE LetInstOuter ----
EXTENDS Naturals
CONSTANT k
J == INSTANCE LetInstInner WITH c <- k + 1
====
