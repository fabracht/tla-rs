---- MODULE bounded_nat_membership ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
InvOk == 1000 \in Nat
====
