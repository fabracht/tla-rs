---- MODULE theorem_redefined_instance ----
EXTENDS Naturals
VARIABLE x
---- MODULE Inner ----
THEOREM T == TRUE
====
T == INSTANCE M
Init == x = 0
Next == x' = (x + 1) % 3
Inv == T!Ok
====
