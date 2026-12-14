---- MODULE AssertPropertyStep ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Prop == []<><<Assert(x < 2, "a") /\ x' = x + 1>>_x
====
