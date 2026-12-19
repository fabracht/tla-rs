---- MODULE NestedMid ----
EXTENDS Naturals
CONSTANT d
VARIABLE w
B == INSTANCE NestedBase WITH c0 <- d * 2, v <- w
Second == B!Op!2 + 1
Bounded == B!Op!3!(1)
====
