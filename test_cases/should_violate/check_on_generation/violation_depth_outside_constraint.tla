---- MODULE violation_depth_outside_constraint ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Con == x < 3
Inv == x # 3
====
