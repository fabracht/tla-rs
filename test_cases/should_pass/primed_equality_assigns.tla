---- MODULE primed_equality_assigns ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x = 0 /\ (x = 1)'
Inv == x \in {0, 1}
====
