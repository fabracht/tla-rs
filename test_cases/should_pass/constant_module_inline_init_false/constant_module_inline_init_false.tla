---- MODULE constant_module_inline_init_false ----
EXTENDS Naturals
CONSTANT N
Spec == N > 5 /\ (1 = 2) /\ [][TRUE]_<<>>
====
