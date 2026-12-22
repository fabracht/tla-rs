---- MODULE limit ----
EXTENDS Naturals
VARIABLE x
Rejects(limit) == \E n \in {5, 500} : n \notin limit
Limit == IF x < 4 THEN 0..100 ELSE Nat
Init == x = 0
Next == x < 5 /\ x' = x + 1
Inv == Rejects(Limit)
====
