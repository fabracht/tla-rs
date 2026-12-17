---- MODULE tlcext_trace_fairness ----
EXTENDS Naturals, Sequences, TLCExt
VARIABLE x
Init == x = 0
Climb == x < 3 /\ Len(Trace) = x + 1 /\ x' = x + 1
Reset == x = 3 /\ x' = 0
Spec == Init /\ [][Climb \/ Reset]_x /\ WF_x(Climb) /\ WF_x(Reset)
ReachesTop == []<>(x = 3)
====
