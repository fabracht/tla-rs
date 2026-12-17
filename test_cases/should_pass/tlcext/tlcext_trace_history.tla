---- MODULE tlcext_trace_history ----
EXTENDS Naturals, Sequences, TLCExt
VARIABLES x, h
Init == x \in {0, 1} /\ h = 0
Next == x < 6 /\ \E d \in {1, 2} : x' = x + d /\ h' = Len(Trace)
TraceEndsHere == Trace[Len(Trace)] = [x |-> x, h |-> h]
TraceLength == Len(Trace) = h + 1
TraceStartsInit == Trace[1].x \in {0, 1} /\ Trace[1].h = 0
TraceSteps == \A i \in 1..(Len(Trace) - 1) : Trace[i + 1].x - Trace[i].x \in {1, 2}
TraceHistory == \A i \in 1..Len(Trace) : Trace[i].h = i - 1
====
