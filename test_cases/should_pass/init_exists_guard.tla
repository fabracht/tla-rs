---- MODULE init_exists_guard ----
EXTENDS Integers
VARIABLE x
Init == \E n \in {-2, 2} : n > 0 /\ x = 7 % n
Next == UNCHANGED x
====
