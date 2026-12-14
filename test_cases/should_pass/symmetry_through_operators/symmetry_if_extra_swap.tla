---- MODULE symmetry_if_extra_swap ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
Sym == IF TRUE THEN Permutations({a, b, c}) \cup {a :> b @@ b :> a} ELSE {}
Init == x \in {a, b, c}
Next == x' \in {a, b, c}
====
