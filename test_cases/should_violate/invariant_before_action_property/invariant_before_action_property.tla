---- MODULE invariant_before_action_property ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == x /= 2
Prop == [][x' = x + 1 /\ x' /= 2]_x
Con == x' /= 2
SCon == x /= 2
====
