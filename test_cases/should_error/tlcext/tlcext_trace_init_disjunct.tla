---- MODULE tlcext_trace_init_disjunct ----
EXTENDS Naturals, Sequences, TLCExt
VARIABLES x, h
Init == x = 0 /\ (h = Len(Trace) \/ h = 5)
Next == UNCHANGED <<x, h>>
====
