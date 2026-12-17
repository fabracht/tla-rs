---- MODULE tlcext_trace_symmetry_instance ----
EXTENDS TLC, Naturals, FiniteSets
CONSTANT Proc
VARIABLE s
Init == s = {}
Next == \E p \in Proc : p \notin s /\ s' = s \cup {p}
Sym == Permutations(Proc)
I(x) == INSTANCE tlcext_trace_symmetry_helper WITH s <- x
Inv == I(s)!Ok
====
