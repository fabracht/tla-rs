---- MODULE IOAHM ----
EXTENDS Naturals
CONSTANT c
VARIABLE x
Inc(a) == a + c
Twice(F(_), a) == F(F(a))
Fold(F(_, _), a, b) == F(F(a, b), b)
Both(F(_), a) == F(Inc(a))
BoundQ(F(_), a) == \E k \in {50} : F(F(a)) = k
ReadX(F(_)) == F(x)
Act(S(_)) == S(x + 1)
J == INSTANCE IOALeaf WITH d <- c
====
