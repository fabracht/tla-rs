---- MODULE initial_property_level ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {0, 1}
Next == x < 3 /\ x' = x + 1
InitialLevel == TLCGet("level") = 1
====
