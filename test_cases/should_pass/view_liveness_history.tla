---- MODULE view_liveness_history ----
EXTENDS Naturals, Sequences, TLC
VARIABLES x, h
vars == <<x, h>>
Init == x = 0 /\ h = <<>>
Next == x' = (x + 1) % 4 /\ h' = Append(h, x)
Spec == Init /\ [][Next]_vars /\ WF_vars(Next)
V == x
P == []<>(x = 1)
====
