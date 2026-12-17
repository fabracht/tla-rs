---- MODULE IOAInit ----
EXTENDS Naturals
CONSTANT c
VARIABLE x
Start(F(_)) == x \in {F(0), F(1)}
Act(S(_)) == S(x + 1)
====
