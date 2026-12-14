---- MODULE AssertEnabledInitial ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
A == Assert(x > 0, "i") /\ x' = x + 10
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next) /\ WF_x(A)
Prop == <>(x = 3)
====
