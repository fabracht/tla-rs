---- MODULE constant_module_inline_init_like_definition ----
EXTENDS Naturals
CONSTANT N
Big == N > 5
Spec == N > 5 /\ [][TRUE]_<<>>
====
