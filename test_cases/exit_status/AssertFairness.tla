---- MODULE AssertFairness ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
A == Assert(x < 2, "f") /\ x < 3 /\ x' = x + 1
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(A)
Prop == <>(x = 3)
====
