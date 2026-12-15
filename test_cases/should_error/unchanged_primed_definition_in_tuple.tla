---- MODULE unchanged_primed_definition_in_tuple ----
EXTENDS Naturals
VARIABLES x, y
Q == y' + 1
Init == x = 0 /\ y = 0
Next == x < 2 /\ x' = x + 1 /\ y' = y /\ UNCHANGED <<x, Q>>
====
