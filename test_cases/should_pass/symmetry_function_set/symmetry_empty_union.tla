---- MODULE symmetry_empty_union ----
EXTENDS TLC, Naturals
CONSTANT a, b
VARIABLE x
Sym == {} \cup {}
Init == x \in {a, b}
Next == x' \in {a, b}
====
