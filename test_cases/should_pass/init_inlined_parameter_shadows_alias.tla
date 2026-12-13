---- MODULE init_inlined_parameter_shadows_alias ----
EXTENDS Naturals
VARIABLE x
G(p) == p = 1
RECURSIVE F(_)
F(p) == IF p <= 0 THEN G(1) ELSE F(p - 1)
Init == x \in 0..3 /\ F(x)
Next == UNCHANGED x
====
