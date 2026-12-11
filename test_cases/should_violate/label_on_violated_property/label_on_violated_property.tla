---- MODULE label_on_violated_property ----
EXTENDS Integers

VARIABLE x

vars == <<x>>

Init == x = 0

Next == (x < 2 /\ x' = x + 1) \/ (x = 2 /\ UNCHANGED x)

Spec == Init /\ [][Next]_vars /\ (fair :: WF_vars(Next))

Never == never :: <>(x = 5)
====
