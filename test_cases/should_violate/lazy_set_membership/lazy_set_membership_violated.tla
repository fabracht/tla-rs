---- MODULE lazy_set_membership_violated ----
EXTENDS Naturals
VARIABLE x
Init == x = 1
Next == x < 3 /\ x' = x + 1
Inv == [i \in 0..0 |-> x] \in {g \in [0..0 -> Nat] : g[0] < 3}
====
