---- MODULE tlcset_negative_index_fairness ----
EXTENDS Integers, TLC
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
Next == x' = (x + 1) % 3 /\ UNCHANGED y
A == y' = y + 1 \/ TLCSet(-1, TRUE)
Spec == Init /\ [][Next]_vars /\ WF_y(A)
Prop == <>(x = 5)
====
