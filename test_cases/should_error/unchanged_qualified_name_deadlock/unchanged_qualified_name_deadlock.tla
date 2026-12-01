---- MODULE unchanged_qualified_name_deadlock ----
EXTENDS Naturals
VARIABLE x
M == INSTANCE UQVars WITH y <- x
Init == x = 0
Next == \/ x < 2 /\ x' = x + 1
        \/ x = 2 /\ x' = 3 /\ UNCHANGED M!vars
Inv == x < 3
====
