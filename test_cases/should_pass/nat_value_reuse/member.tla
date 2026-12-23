---- MODULE member ----
EXTENDS Naturals
VARIABLE x
Allowed(limits) == \A i \in {1, 2} : 500 \in limits[i]
Init == x = 0
Next == x < 5 /\ x' = x + 1
Inv == Allowed(<<Nat, IF x < 4 THEN Nat ELSE 0..100>>) = (x < 4)
====
