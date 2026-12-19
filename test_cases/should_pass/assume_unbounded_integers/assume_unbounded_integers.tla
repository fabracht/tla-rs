---- MODULE assume_unbounded_integers ----
EXTENDS AUIBase, Integers
ASSUME 1000 \in Nat /\ -1000 \in Int /\ {500} \subseteq Nat /\ {500} \in SUBSET Nat
ASSUME 500 \in Nat \ {0} /\ [a |-> 500] \in [a : Nat] /\ N \in Int
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
====
