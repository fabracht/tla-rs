---- MODULE tlcext_trace_symmetry ----
EXTENDS Naturals, Sequences, TLC, TLCExt
CONSTANTS p1, p2
Procs == {p1, p2}
VARIABLES x, y
Other(p) == CHOOSE q \in Procs : q # p
Init == x = p1 /\ y = 0
Next == y < 3 /\ y' = y + 1 /\ x' = Other(x)
Sym == Permutations(Procs)
Alternates == \A i \in 1..Len(Trace) - 1 : Trace[i].x # Trace[i + 1].x
Counts == \A i \in 1..Len(Trace) : Trace[i].y = i - 1
StartsInit == Trace[1] = [x |-> p1, y |-> 0]
EndsHere == Trace[Len(Trace)] = [x |-> x, y |-> y]
====
