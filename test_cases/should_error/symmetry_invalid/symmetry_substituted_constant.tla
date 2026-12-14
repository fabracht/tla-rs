---- MODULE symmetry_substituted_constant ----
EXTENDS TLC, FiniteSets
CONSTANT a, b, c, P
VARIABLE x
FS == [{a, b, c} -> {a, b, c}]
Sym == P
Init == x \in {a, b}
Next == x' \in {a, b}
====
