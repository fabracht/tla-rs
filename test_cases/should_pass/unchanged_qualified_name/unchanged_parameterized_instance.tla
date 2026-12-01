---- MODULE unchanged_parameterized_instance ----
EXTENDS Naturals
VARIABLE x
P(v) == INSTANCE UQVars WITH y <- x
Init == x = 0
Next == \/ x < 2 /\ x' = x + 1
        \/ x = 2 /\ x' = 2 /\ UNCHANGED P(1)!vars
Inv == x < 3
====
