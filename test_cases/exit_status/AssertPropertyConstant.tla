---- MODULE AssertPropertyConstant ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Prop == []<>(IF x = 2 THEN Assert(FALSE, "l") ELSE TRUE)
====
