---- MODULE primed_record ----
EXTENDS Naturals
VARIABLES a, b
Init == a = 0 /\ b = 0
Next == b < 2 /\ [f |-> a]' = [f |-> 1] /\ b' = b + 1
====
