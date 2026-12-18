---- MODULE constant_module_overridden_init_true ----
EXTENDS Naturals
CONSTANT N
Zeta == N > 1
Other == N > 0
Spec == Zeta /\ [][TRUE]_<<>>
====
