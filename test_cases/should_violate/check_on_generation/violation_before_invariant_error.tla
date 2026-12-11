---- MODULE violation_before_invariant_error ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
InvA == x < 2
InvB == IF x = 2 THEN 7 ELSE TRUE
====
