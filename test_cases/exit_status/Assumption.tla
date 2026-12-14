---- MODULE Assumption ----
EXTENDS Naturals
CONSTANT N
ASSUME N > 5
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
