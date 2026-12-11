---- MODULE symmetry_sequences ----
EXTENDS TLC
CONSTANT a, b
VARIABLE x

Sym == {<<a, b>>, <<b, a>>}
Init == x \in {a, b}
Next == x' \in {a, b}
====
