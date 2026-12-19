---- MODULE trailing_first_header ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE B
Init == x = 0
Next == x' = 1 - x
Inv == I!V = 2
====
---- MODULE A ----
---- MODULE B ----
V == 1
====
AV == 0
====
---- MODULE B ----
V == 2
====
