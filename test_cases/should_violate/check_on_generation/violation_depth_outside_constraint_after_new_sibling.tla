---- MODULE violation_depth_outside_constraint_after_new_sibling ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ (x < 3 /\ x' = x + 1)
        \/ (x = 1 /\ x' = 10)
Inv == x # 10
Con == x < 5
====
