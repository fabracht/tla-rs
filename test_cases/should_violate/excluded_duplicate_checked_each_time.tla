---- MODULE excluded_duplicate_checked_each_time ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Up == \E i \in {1, 2} : x' = x + 1
Down == x' = x - 1 /\ x > -3
Next == Up \/ Down
Inv == TLCGet("generated") < 3
Constr == x < 1
====
