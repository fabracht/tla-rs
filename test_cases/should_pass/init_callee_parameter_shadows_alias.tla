---- MODULE init_callee_parameter_shadows_alias ----
EXTENDS Naturals
VARIABLE x
RECURSIVE G(_)
G(p) == p = 1 \/ G(p - 1)
RECURSIVE F(_)
F(p) == IF p <= 0 THEN G(1) ELSE F(p - 1)
Init == x \in 0..3 /\ F(x)
Next == UNCHANGED x
====
