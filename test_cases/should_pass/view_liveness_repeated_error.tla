---- MODULE view_liveness_repeated_error ----
EXTENDS Naturals, Sequences, TLC, FiniteSets
VARIABLES x, h
vars == <<x, h>>
Start == x = 0 /\ \E i \in {0, 1} : x' = 1 /\ h' = i /\ TLCSet(1, 0)
Loop == x = 1 /\ h = 1 /\ \/ \E i \in 1..3 : x' = 2 /\ h' = 1 /\ TLCSet(1, i)
                          \/ x' = 3 /\ h' = 1 /\ TLCSet(1, 0)
Zero == x = 1 /\ h = 0 /\ x' = 2 /\ h' = 0 /\ TLCSet(1, 0)
Fin == x = 2 /\ x' = 4 /\ h' = h /\ TLCSet(1, 0)
Next == Start \/ Loop \/ Zero \/ Fin
Init == x = 0 /\ h = 0
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
V == x
C == IF x = 2 /\ h = 1 THEN (TLCGet(1) < 2 \/ Assert(FALSE, "second")) ELSE TRUE
Prop == <>(x = 4)
====
