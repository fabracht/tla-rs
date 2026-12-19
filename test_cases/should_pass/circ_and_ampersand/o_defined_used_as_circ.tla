---- MODULE o_defined_used_as_circ ----
EXTENDS Naturals
VARIABLE x
a \o b == a - b
Init == x = 10 \circ 3
Next == UNCHANGED x
Inv == x = 7
====
