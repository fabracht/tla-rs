---- MODULE lazy_set_membership ----
EXTENDS Naturals
VARIABLE x
Bounded(S) == UNION {[0..n -> S] : n \in {1}}
Init == x = 1
Next == x < 3 /\ x' = x + 1
Pair == [i \in 0..1 |-> x + i]
Inv == /\ Pair \in UNION {[0..1 -> Nat]}
       /\ Pair \in {g \in [0..1 -> Nat] : g[0] < g[1]}
       /\ Pair \in Bounded(Nat)
       /\ x \in {n \in Nat : n > 0}
       /\ x \notin {n \in Nat : n > 5}
       /\ Pair \notin {g \in Bounded(Nat) : g[0] > g[1]}
====
