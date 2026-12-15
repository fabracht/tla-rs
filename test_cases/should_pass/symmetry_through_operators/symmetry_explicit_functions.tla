---- MODULE symmetry_explicit_functions ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
Sym == {a :> a @@ b :> b, a :> b @@ b :> a}
Init == x \in {a, b, c}
Next == x' \in {a, b, c}
====
