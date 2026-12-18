---- MODULE unchanged_instance_tuple ----
EXTENDS Naturals
VARIABLES q, x
M == INSTANCE PrimedTupleVars WITH y <- x
Init == q = 0 /\ x = 0
Next == q' = 1 - q /\ UNCHANGED M!vars
====
