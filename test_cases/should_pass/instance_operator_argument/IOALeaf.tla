---- MODULE IOALeaf ----
EXTENDS Naturals
CONSTANT d
Inc(a) == a + d
Thrice(F(_), a) == F(F(F(a)))
====
