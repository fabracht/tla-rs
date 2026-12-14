---- MODULE symmetry_definition_enumeration ----
EXTENDS TLC
CONSTANT a, b, c
VARIABLE x
Perms == {a :> b @@ b :> a, a :> a @@ b :> b}
Sym == Perms
Init == x \in {a, b, c}
Next == x' \in {a, b, c}
====
