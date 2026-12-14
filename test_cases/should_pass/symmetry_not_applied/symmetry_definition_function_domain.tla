---- MODULE symmetry_definition_function_domain ----
EXTENDS TLC, Naturals, FiniteSets
CONSTANT a, b, c
VARIABLE x
G == [i \in {{f \in [{a, b, c} -> {a, b, c}] : f[a] # f[b] /\ f[b] # f[c] /\ f[a] # f[c]}} |-> i]
Sym == G[Permutations({a, b, c})]
Init == x \in {a, b}
Next == x' \in {a, b}
====
