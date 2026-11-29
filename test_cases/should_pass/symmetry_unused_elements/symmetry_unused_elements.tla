---- MODULE symmetry_unused_elements ----
EXTENDS TLC
CONSTANT S, T
VARIABLE x
Sym == Permutations(S) \union Permutations(T)
Init == x \in S
Go(s) == x # s /\ x' = s
Next == \E s \in S : Go(s)
Spec == Init /\ [][Next]_x /\ \A s \in S : SF_x(Go(s))
Prop == \A s \in S : []<>(x = s)
====
