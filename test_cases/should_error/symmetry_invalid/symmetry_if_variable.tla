---- MODULE symmetry_if_variable ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
Sym == IF x = a THEN Permutations({a, b, c}) ELSE {}
Init == x \in {a, b, c}
Next == x' \in {a, b, c}
====
