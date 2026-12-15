---- MODULE symmetry_choose_mixed ----
EXTENDS TLC, FiniteSets
CONSTANT a, b, c
VARIABLE x
Sym == CHOOSE s \in {[{a, b} -> {a, b}], {}} : TRUE
Init == x \in {a, b}
Next == x' \in {a, b}
====
