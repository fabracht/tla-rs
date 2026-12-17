---- MODULE tlcext_trace_symmetry_helper ----
EXTENDS Naturals, FiniteSets, Sequences, TLCExt
VARIABLE s
Ok == Len(Trace) = Cardinality(s) + 1
====
