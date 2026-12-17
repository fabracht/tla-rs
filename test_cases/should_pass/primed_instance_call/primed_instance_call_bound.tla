---- MODULE primed_instance_call_bound ----
EXTENDS Naturals
VARIABLES x, z
Init == x = 0 /\ z = 0
Next == z < 3 /\ z' = z + 1 /\ \E y \in {1, 2} : y' = 2 /\ x' = 3 - y
y == x
Inv == x # 2
====
