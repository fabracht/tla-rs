---- MODULE violation_depth_after_new_sibling ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ (x < 3 /\ x' = x + 1)
        \/ x' = 0
Prop == [][x' # 0]_x
====
