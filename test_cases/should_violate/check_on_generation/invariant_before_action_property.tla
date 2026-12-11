---- MODULE invariant_before_action_property ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
A == x = 0 /\ x' = 1
B == x = 0 /\ x' = 2
Next == A \/ B
Inv == x /= 1
Prop == [][x' /= 2]_x
====
