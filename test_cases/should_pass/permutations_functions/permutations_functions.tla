---- MODULE permutations_functions ----
EXTENDS TLC, Integers, FiniteSets
CONSTANT a, b, c
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == /\ \A p \in Permutations({a, b}) : p[p[a]] = a
       /\ \A p \in Permutations({a, b, c}) : DOMAIN p = {a, b, c} /\ {p[e] : e \in {a, b, c}} = {a, b, c}
       /\ Cardinality(Permutations({a, b, c})) = 6
       /\ Permutations({1, 2}) = {<<1, 2>>, <<2, 1>>}
       /\ Permutations({}) = {<<>>}
       /\ [e \in {a, b} |-> e] \in Permutations({a, b})
====
