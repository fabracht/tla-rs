---- MODULE Sym ----
EXTENDS Naturals, TLC
CONSTANT P
VARIABLE s
Init == s = {}
Next == \E p \in P : p \notin s /\ s' = s \cup {p}
Perms == Permutations(P)
====
