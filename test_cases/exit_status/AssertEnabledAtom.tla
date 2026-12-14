---- MODULE AssertEnabledAtom ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
A == Assert(x < 2, "e") /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Prop == []<>ENABLED A
====
