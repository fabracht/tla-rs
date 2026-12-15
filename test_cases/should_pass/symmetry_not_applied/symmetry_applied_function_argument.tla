---- MODULE symmetry_applied_function_argument ----
EXTENDS TLC, Naturals, FiniteSets
CONSTANT a, b, c
VARIABLE x
F == [i \in SUBSET Permutations({a, b, c}) |-> i]
Sym == F[{f \in [{a, b, c} -> {a, b, c}] : \A u, v \in {a, b, c} : f[u] = f[v] => u = v}]
Init == x \in {a, b}
Next == x' \in {a, b}
====
