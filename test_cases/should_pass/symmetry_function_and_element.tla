---- MODULE symmetry_function_and_element ----
EXTENDS Naturals, TLC
CONSTANT P
VARIABLE f, owner
Init == f = [p \in P |-> 0] /\ owner = CHOOSE p \in P : TRUE
Next == \E p \in P : /\ f' = [f EXCEPT ![p] = 1 - @]
                     /\ owner' \in P
Sym == Permutations(P)
====
