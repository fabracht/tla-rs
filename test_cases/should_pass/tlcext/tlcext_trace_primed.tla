---- MODULE tlcext_trace_primed ----
EXTENDS TLC, TLCExt, Naturals, FiniteSets, Sequences
CONSTANT Proc
VARIABLE s
Init == s = {}
Step == \E p \in Proc : p \notin s /\ s' = s \cup {p}
Depth == Len(Trace) = Cardinality(s) + 1
Next == Step /\ Depth'
====
