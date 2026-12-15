---- MODULE subexpression_selector ----
EXTENDS Naturals
CONSTANT N
VARIABLE x

THEOREM Thm == 1 + 1 = 2
ASSUME Positive == N > 0
Bound == N + 1

ASSUME Thm!:
ASSUME Positive!:
ASSUME Bound!: = 4

Init == x = 0
Next == x < Bound!: /\ x' = x + 1
Inv == x <= Bound!:
====
