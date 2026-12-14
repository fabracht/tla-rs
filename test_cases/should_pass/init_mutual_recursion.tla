---- MODULE init_mutual_recursion ----
EXTENDS Naturals
VARIABLE x
RECURSIVE F1(_), F2(_), F3(_), F4(_), F5(_), F6(_)
F1(p1) == p1 <= 0 \/ F2(p1 - 1) \/ F3(p1 - 1) \/ F4(p1 - 1) \/ F5(p1 - 1) \/ F6(p1 - 1)
F2(p2) == p2 <= 0 \/ F1(p2 - 1) \/ F3(p2 - 1) \/ F4(p2 - 1) \/ F5(p2 - 1) \/ F6(p2 - 1)
F3(p3) == p3 <= 0 \/ F1(p3 - 1) \/ F2(p3 - 1) \/ F4(p3 - 1) \/ F5(p3 - 1) \/ F6(p3 - 1)
F4(p4) == p4 <= 0 \/ F1(p4 - 1) \/ F2(p4 - 1) \/ F3(p4 - 1) \/ F5(p4 - 1) \/ F6(p4 - 1)
F5(p5) == p5 <= 0 \/ F1(p5 - 1) \/ F2(p5 - 1) \/ F3(p5 - 1) \/ F4(p5 - 1) \/ F6(p5 - 1)
F6(p6) == p6 <= 0 \/ F1(p6 - 1) \/ F2(p6 - 1) \/ F3(p6 - 1) \/ F4(p6 - 1) \/ F5(p6 - 1)
Init == x \in 0..2 /\ F1(x)
Next == UNCHANGED x
====
