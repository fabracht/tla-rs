---- MODULE tlcext_trace ----
EXTENDS Naturals, Sequences, TLCExt
VARIABLES x, h
Init == x = 0 /\ h = Len(Trace)
Next == UNCHANGED <<x, h>>
====
