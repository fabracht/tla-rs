---- MODULE symmetry_infix_operator ----
EXTENDS TLC, FiniteSets
CONSTANT a, b, c
VARIABLE x
S ++ T == IF TRUE THEN S \cup T ELSE {}
Sym == Permutations({a, b}) ++ Permutations({c})
Init == x \in {a, b}
Next == x' \in {a, b}
====
