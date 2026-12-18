---- MODULE constant_module_overridden_init_false ----
EXTENDS Naturals
CONSTANT N
Zeta == N > 1
Other == N > 9
Spec == Zeta /\ [][TRUE]_<<>>
====
