---- MODULE primed_instance_call_let_nested ----
EXTENDS Naturals, PrimedLets
Init == x = 0 /\ y = 0
Next == x < 3 /\ Nested' = x + 1 /\ UNCHANGED y
Inv == y = 0
====
