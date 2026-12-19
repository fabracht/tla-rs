---- MODULE SelectedBase ----
EXTENDS Naturals
CONSTANT K
VARIABLE y
Inv == /\ y \in 0..K
       /\ y < K
Steps(n) == \/ y < n /\ y' = y + 1
            \/ y = n /\ y' = 0
            \/ y' = 99
====
