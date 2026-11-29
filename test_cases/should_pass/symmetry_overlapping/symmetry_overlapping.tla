---- MODULE symmetry_overlapping ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x, y
Sym == Permutations({a, b}) \cup Permutations({b, c})
Init == x \in {a, b, c} /\ y \in {a, b, c}
Next == x' \in {a, b, c} /\ y' \in {a, b, c}
====
