---- MODULE symmetry_liveness_call ----
EXTENDS TLC, Naturals
CONSTANT Procs
VARIABLE x
PermsOf(S) == Permutations(S)
Sym == IF Procs = {} THEN {} ELSE PermsOf(Procs)
Init == x = [p \in Procs |-> 0]
Next == \E p \in Procs : x[p] = 0 /\ x' = [x EXCEPT ![p] = 1]
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Done == <>(\A p \in Procs : x[p] = 1)
====
