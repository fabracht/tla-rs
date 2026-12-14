---- MODULE symmetry_if ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
Sym == IF TRUE THEN Permutations({a, b, c}) ELSE {}
Init == x \in {a, b, c}
Next == x' \in {a, b, c}
====
