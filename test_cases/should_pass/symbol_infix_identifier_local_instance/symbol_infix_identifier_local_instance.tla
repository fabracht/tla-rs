---- MODULE symbol_infix_identifier_local_instance ----
EXTENDS IdentLocalMiddle
VARIABLE x
Init == x = 0
Next == x' = x
Inv == M = 5 /\ N = 7
====
