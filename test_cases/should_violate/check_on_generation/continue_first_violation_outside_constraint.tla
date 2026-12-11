---- MODULE continue_first_violation_outside_constraint ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {0, 1}
Next == x' = (x + 1) % 6 \/ x' = (x + 2) % 6
Con == x < 4
InvA == x # 3
InvB == x \notin {3, 4}
====
