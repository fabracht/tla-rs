---- MODULE symmetry_union_call ----
EXTENDS TLC, Naturals
CONSTANT A, B
VARIABLE x, y
Both(S, T) == Permutations(S) \cup Permutations(T)
Sym == Both(A, B)
Init == x = [p \in A |-> 0] /\ y = [q \in B |-> 0]
Next == \/ \E p \in A : x[p] < 1 /\ x' = [x EXCEPT ![p] = 1] /\ y' = y
        \/ \E q \in B : y[q] < 1 /\ y' = [y EXCEPT ![q] = 1] /\ x' = x
====
