---- MODULE continue_reports_in_generation_order ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Up == \E i \in {1, 2} : x' = x + 1
Down == x' = x - 1 /\ x > -1
Next == Up \/ Down
InvA == TLCGet("generated") # 3
InvB == x > -1
Constr == x < 1
====
