---- MODULE QualifiedSubscriptFairness ----
EXTENDS Naturals
VARIABLES x
M == INSTANCE Q WITH y <- x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Spec == Init /\ [][Next]_M!vars /\ WF_M!vars(Next)
Prop == <>(x = 2)
====
