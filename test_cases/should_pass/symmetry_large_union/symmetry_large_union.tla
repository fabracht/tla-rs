---- MODULE symmetry_large_union ----
EXTENDS TLC
CONSTANT S, T
VARIABLE x
Sym == Permutations(S) \cup Permutations(T)
Init == x \in S \cup T
Next == x' \in S \cup T
====
