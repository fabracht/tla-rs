---- MODULE view_symmetry_renamed ----
EXTENDS TLC, Naturals
CONSTANT P
VARIABLES f, owner
Init == f = [p \in P |-> 0] /\ owner = (CHOOSE p \in P : TRUE)
Next == \/ \E p \in P : f[p] < 2 /\ f' = [f EXCEPT ![p] = @ + 1] /\ UNCHANGED owner
        \/ \E p \in P : owner' = p /\ UNCHANGED f
V == f
Sym == Permutations(P)
====
