---- MODULE DomainOverNat ----
EXTENDS Naturals
VARIABLE x
fn[n \in Nat] == <<1>>[x + 5]
Inv == /\ 0 \in DOMAIN [y \in Nat |-> <<1>>[x + 5]]
       /\ 0 \in DOMAIN fn
Init == x = 0
Next == x' = 1 - x
====
