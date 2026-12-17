---- MODULE IPOLeaf ----
EXTENDS Naturals
CONSTANT c
VARIABLE x
Add1(a) == a + c
Twice(F(_), a) == F(F(a))
Step(a) == x' = a % 3
Act(S(_)) == S(x + 1)
====
