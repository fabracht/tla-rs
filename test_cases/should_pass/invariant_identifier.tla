---- MODULE invariant_identifier ----
EXTENDS Naturals
VARIABLE x
Invariant == x \in 0..2
Holds(P) == P
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
Inv2 ==
  Invariant
Inv3 == Holds(Invariant)
Inv4 == [Invariant |-> x].Invariant = x
THEOREM Spec => []Invariant
====
