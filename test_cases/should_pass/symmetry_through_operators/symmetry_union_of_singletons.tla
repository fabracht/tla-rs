---- MODULE symmetry_union_of_singletons ----
EXTENDS TLC, FiniteSets
CONSTANT a, b, c
VARIABLE x
Sym == UNION {{p} : p \in [{a, b} -> {a, b}]}
Init == x \in {a, b}
Next == x' \in {a, b}
====
