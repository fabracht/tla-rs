---- MODULE symmetry_function_application ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
Sym == <<Permutations({a, b})>>[1]
Init == x \in {a, b, c}
Next == x' \in {a, b, c}
====
