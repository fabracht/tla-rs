---- MODULE ampersand_let_local ----
EXTENDS Naturals
VARIABLE x
LOCAL a & b == a * b
Init == x = LET a | b == a + b IN 2 & 3 | 1
Next == UNCHANGED x
Inv == x = 7
====
