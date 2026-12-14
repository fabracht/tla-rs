---- MODULE RefinementParameterized ----
EXTENDS Naturals
VARIABLE x
Procs == {1, 2}
Init == x = [p \in Procs |-> 0]
Next == \E p \in Procs : x[p] < 3 /\ x' = [x EXCEPT ![p] = x[p] + 1]
Spec == Init /\ [][Next]_x
A(p) == INSTANCE RefAbsBound WITH y <- x[p], Limit <- 2
Refinement == \A p \in Procs : A(p)!Spec
====
