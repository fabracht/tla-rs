---- MODULE QualifiedSubscriptBox ----
EXTENDS Naturals
VARIABLES x
M == INSTANCE Q WITH y <- x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Spec == Init /\ [][Next]_x
Prop == [][x' = x + 1 /\ x < 2]_M!vars
====
