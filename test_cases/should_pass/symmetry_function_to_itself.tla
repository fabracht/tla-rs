---- MODULE symmetry_function_to_itself ----
EXTENDS TLC, Integers, FiniteSets
CONSTANT S
VARIABLE p, n
Bij == {f \in [S -> S] : \A x, y \in S : f[x] = f[y] => x = y}
Sym == Permutations(S)
Init == /\ p \in Bij
        /\ n = 0
Next == /\ n < 2
        /\ n' = n + 1
        /\ \E q \in Bij : p' = [e \in S |-> q[p[e]]]
Inv == \A e \in S : p[p[p[e]]] \in S
====
