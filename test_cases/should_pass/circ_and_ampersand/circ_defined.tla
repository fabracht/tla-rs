---- MODULE circ_defined ----
EXTENDS Naturals
VARIABLE x
a \circ b == a - b
Init == x = 10 \o 3 \circ 2
Next == UNCHANGED x
Inv == x = 5
====
