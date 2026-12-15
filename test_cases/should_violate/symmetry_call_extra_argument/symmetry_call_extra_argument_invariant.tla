---- MODULE symmetry_call_extra_argument_invariant ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
P2(S, T) == Permutations(S)
Sym == P2({a, b}, {c})
Init == x \in {a}
Next == x' \in {a, b}
Inv == x = a
====
