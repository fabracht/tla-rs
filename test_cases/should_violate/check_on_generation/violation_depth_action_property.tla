---- MODULE violation_depth_action_property ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x + 1
Prop == [][x' # 4]_x
====
