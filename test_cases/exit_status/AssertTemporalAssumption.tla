---- MODULE AssertTemporalAssumption ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next) /\ <>(Assert(x < 2, "a") /\ x = 5)
Prop == <>(x = 3)
====
