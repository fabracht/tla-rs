---- MODULE primed_enabled_E4 ----
EXTENDS Naturals
VARIABLE x
A(i) == x = i /\ x' = i + 1
Init == x = 0
Next == \E i \in 0..3 : x < 3 /\ x' = x + 1 /\ (ENABLED A(i))'
====
