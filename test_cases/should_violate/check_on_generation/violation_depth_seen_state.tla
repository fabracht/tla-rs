---- MODULE violation_depth_seen_state ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Prop == [][x' # 0]_x
====
