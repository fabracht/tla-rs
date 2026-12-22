---- MODULE enumerated ----
EXTENDS Naturals
VARIABLE x
Big(limit) == {n \in limit : n > 98}
Init == x = 0
Next == x < 5 /\ x' = x + 1
Inv == Big(IF x < 4 THEN 0..100 ELSE Nat) # {}
====
