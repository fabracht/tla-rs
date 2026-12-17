---- MODULE tlcext_trace_symmetry_operator_argument ----
EXTENDS TLC, TLCExt, Naturals, FiniteSets, Sequences
CONSTANT Proc
VARIABLE s
Init == s = {}
Next == \E p \in Proc : p \notin s /\ s' = s \cup {p}
Sym == Permutations(Proc)
I(x) == INSTANCE tlcext_apply_helper WITH s <- x
Depth(y) == Len(Trace) = Cardinality(s) + y
Inv == I(s)!Apply(Depth)
====
