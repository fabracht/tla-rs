---- MODULE symmetry_parenthesized_definition ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
Perms == Permutations({a, b}) \cup Permutations({a, b})
Sym == (Perms)
Init == x \in {a, b, c}
Next == x' \in {a, b, c}
====
