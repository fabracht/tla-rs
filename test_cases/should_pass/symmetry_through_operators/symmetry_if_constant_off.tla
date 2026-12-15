---- MODULE symmetry_if_constant_off ----
EXTENDS TLC, Naturals
CONSTANT Procs, UseSym
VARIABLE x
Sym == IF UseSym THEN Permutations(Procs) ELSE {}
Init == x = [p \in Procs |-> 0]
Next == \E p \in Procs : x[p] < 2 /\ x' = [x EXCEPT ![p] = @ + 1]
Inv == \A p \in Procs : x[p] <= 2
====
