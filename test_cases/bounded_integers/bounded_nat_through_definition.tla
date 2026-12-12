---- MODULE bounded_nat_through_definition ----
EXTENDS Naturals
VARIABLE x
Counter == Nat
Init == x = 0
Next == x < 150 /\ x' = x + 50
TypeOK == x \in Counter
====
