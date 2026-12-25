---- MODULE ParameterBeforeImport ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
P(Ten) == INSTANCE OrderParameter WITH c <- Ten + x
INSTANCE OrderLibrary
Inv == Ten = 10 /\ P(6)!C = 6 + x
====
