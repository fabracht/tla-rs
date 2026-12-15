---- MODULE symmetry_if_small ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
Sym == IF TRUE THEN Permutations({a, b}) ELSE {}
Init == x \in {a, b, c}
Next == x' \in {a, b, c}
====
