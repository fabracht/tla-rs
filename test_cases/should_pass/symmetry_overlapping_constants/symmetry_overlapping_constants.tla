---- MODULE symmetry_overlapping_constants ----
EXTENDS TLC
CONSTANT S, T
VARIABLE x, y
U == S \cup T
Init == x \in U /\ y = x
Next == \E u \in U \ {x} : x' = u /\ y' = y
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next)
Moves == \A u \in U : []<>(x # u)
====
