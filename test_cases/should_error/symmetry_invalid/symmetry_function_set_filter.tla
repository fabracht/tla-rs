---- MODULE symmetry_function_set_filter ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
Sym == {f \in [{a, b, c} -> {a, b, c}] : \A u, v \in {a, b, c} : u # v => f[u] # f[v]}
Init == x \in {a, b, c}
Next == x' \in {a, b, c}
====
