---- MODULE circ_operator_parameter ----
EXTENDS Naturals
VARIABLE x
F(_ \circ _, a, b) == a \o b
G(_ \o _, a, b) == a \circ b
Init == x = F(+, 1, 2) * G(-, 9, 4)
Next == UNCHANGED x
Inv == x = 15
====
