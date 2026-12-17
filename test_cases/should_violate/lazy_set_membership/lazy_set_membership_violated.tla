---- MODULE lazy_set_membership_violated ----
EXTENDS Naturals
VARIABLE x
Init == x = 1
Next == x < 3 /\ x' = x + 1
Inv == x \in {n \in Nat : n < 3}
====
