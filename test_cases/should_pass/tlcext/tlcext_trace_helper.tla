---- MODULE tlcext_trace_helper ----
EXTENDS Naturals, Sequences, TLCExt
VARIABLE z
Depth == Len(Trace)
Last == Trace[Len(Trace)]
====
