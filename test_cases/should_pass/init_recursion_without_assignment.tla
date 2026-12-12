---- MODULE init_recursion_without_assignment ----
EXTENDS Naturals
VARIABLE x
RECURSIVE Check(_)
Check(n) == IF n = 0 THEN x >= 0 ELSE Check(n-1)
Init == x \in 0..2 /\ \E i \in 1..50 : Check(100 + i)
Next == UNCHANGED x
====
