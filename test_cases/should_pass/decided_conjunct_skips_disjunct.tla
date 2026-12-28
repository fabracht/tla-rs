---- MODULE decided_conjunct_skips_disjunct ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x < 2 /\ (x >= 0 \/ 1 \div 0 = 1) /\ x' = x + 1
====
