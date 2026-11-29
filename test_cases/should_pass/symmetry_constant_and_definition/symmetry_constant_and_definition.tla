---- MODULE symmetry_constant_and_definition ----
EXTENDS TLC
CONSTANT S
VARIABLE x
Init == x \in S
Next == \E s \in S \ {x} : x' = s
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Perms == Permutations(S)
Moves == \A s \in S : <>(x # s)
====
