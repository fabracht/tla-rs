---- MODULE lazy_set_membership ----
EXTENDS Naturals, FiniteSets
VARIABLE x
Bounded(S) == UNION {[0..n -> S] : n \in {1}}
Init == x = 1
Next == x < 3 /\ x' = x + 1
Pair == [i \in 0..1 |-> x + i]
Inv == /\ Pair \in UNION {[0..1 -> Nat]}
       /\ Pair \in Bounded(Nat)
       /\ Pair \in {g \in [0..1 -> Nat] : g[0] < g[1]}
       /\ Pair \notin {g \in [0..1 -> Nat] : g[0] > g[1]}
       /\ {x} \in {s \in SUBSET Nat : Cardinality(s) = 1}
       /\ "a" \notin {y \in 1..2 : y > 5}
====
