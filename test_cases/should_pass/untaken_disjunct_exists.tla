---- MODULE untaken_disjunct_exists ----
EXTENDS Integers, TLC
VARIABLE x
A == x < 3 /\ x' = x + 1 /\ \E i \in {1, 2} : (x' = x + i \/ TLCSet(-1, 1))
Next == A
Init == x = 0
====
