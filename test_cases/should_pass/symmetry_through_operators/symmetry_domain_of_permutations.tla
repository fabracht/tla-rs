---- MODULE symmetry_domain_of_permutations ----
EXTENDS TLC, FiniteSets
CONSTANT a, b, c
VARIABLE x
Sym == DOMAIN [p \in Permutations({a, b}) |-> 1]
Init == x \in {a, b}
Next == x' \in {a, b}
====
