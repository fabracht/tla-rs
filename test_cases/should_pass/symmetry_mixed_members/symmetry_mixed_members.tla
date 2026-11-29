---- MODULE symmetry_mixed_members ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
Sym == Permutations({a, b}) \cup {a :> a @@ c :> c}
Init == x \in {a, b, c}
Next == x' \in {a, b, c}
====
