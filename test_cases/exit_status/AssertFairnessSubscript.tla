---- MODULE AssertFairnessSubscript ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_<<x, Assert(x < 2, "s")>>(Next)
Prop == <>(x = 3)
====
