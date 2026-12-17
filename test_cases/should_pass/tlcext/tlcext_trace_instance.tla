---- MODULE tlcext_trace_instance ----
EXTENDS Naturals
VARIABLE x
H == INSTANCE tlcext_trace_helper WITH z <- x
Init == x = 0
Next == x < 3 /\ x' = x + 1
TraceThroughInstance == H!Depth = x + 1 /\ H!Last = [x |-> x]
====
