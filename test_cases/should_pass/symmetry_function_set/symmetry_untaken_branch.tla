---- MODULE symmetry_untaken_branch ----
EXTENDS TLC
CONSTANT a, b
VARIABLE x
Sym == Permutations({a, b}) \cup {IF TRUE THEN [v \in {a, b} |-> v] ELSE x}
Init == x \in {a, b}
Next == x' \in {a, b}
====
