---- MODULE untaken_disjunct_side_effect_exists ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 0)
A == x < 2 /\ x' = x + 1 /\ \E i \in {1, 2} : (x' = x + i \/ TLCSet(1, 5))
Next == A
Inv == TLCGet(1) = 0
====
