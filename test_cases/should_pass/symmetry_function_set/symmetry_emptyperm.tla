---- MODULE symmetry_emptyperm ----
EXTENDS TLC, Naturals
CONSTANT a, b, c, E
VARIABLE x
P(X) == Permutations(X)
Sym == Permutations({a, b}) \cup P(E)
Init == x \in {a, b, c}
Next == x' \in {a, b, c}
====
