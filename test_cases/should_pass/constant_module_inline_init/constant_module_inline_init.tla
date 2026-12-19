---- MODULE constant_module_inline_init ----
EXTENDS Naturals
CONSTANT N
Holds == TRUE
Spec == Holds /\ N < 5 /\ [][N > 1]_N
====
