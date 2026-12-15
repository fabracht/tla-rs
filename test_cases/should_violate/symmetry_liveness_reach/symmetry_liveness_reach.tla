---- MODULE symmetry_liveness_reach ----
EXTENDS TLC
CONSTANT p1, p2, p3
VARIABLE x
Procs == {p1, p2, p3}
PermsOf(S) == Permutations(S)
Sym == IF TRUE THEN PermsOf(Procs) ELSE {}
Init == x \in Procs
Next == x' \in Procs \ {x}
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Reach == <>(x = p1)
====
