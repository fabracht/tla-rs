---- MODULE symmetry_choose_function_set ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
Sym == {f \in CHOOSE s \in {[{a, b, c} -> {a, b, c}]} : TRUE : f \in Permutations({a, b, c})}
Init == x \in {a, b}
Next == x' \in {a, b}
====
