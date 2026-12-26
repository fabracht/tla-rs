---- MODULE view_liveness_hidden_error ----
EXTENDS Naturals, Sequences, TLC
VARIABLES x, h
vars == <<x, h>>
f == [i \in 0..1 |-> i + 1]
Init == x = 0 /\ h = 0
Next == x' = (x + 1) % 2 /\ h' = f[h]
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
V == x
P == []<>(x = 1)
====
