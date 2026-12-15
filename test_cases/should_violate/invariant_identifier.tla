---- MODULE invariant_identifier ----
EXTENDS Naturals
VARIABLE x
Invariant == x < 2
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x
Inv2 ==
  Invariant
THEOREM Spec => []Invariant
====
