---- MODULE tlcext_trace_fairness_only ----
EXTENDS Naturals, Sequences, TLCExt
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next) /\ WF_x(Len(Trace) > 7 /\ x' = 5)
Cycles == []<>(x = 0)
====
