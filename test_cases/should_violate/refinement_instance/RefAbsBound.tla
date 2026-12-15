---- MODULE RefAbsBound ----
EXTENDS Naturals
CONSTANT Limit
VARIABLE y
Init == y = 0
Next == y < Limit /\ y' = y + 1
Spec == Init /\ [][Next]_y
====
