---- MODULE tlcext_trace_observed ----
EXTENDS tlcext_trace_history, TLC
Observed == TLCSet(9, Len(Trace)) /\ TLCGet(9) = h + 1 /\ TraceHistory
====
