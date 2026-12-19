---- MODULE constant_module_named_false_init ----
EXTENDS Naturals
CONSTANT N
Init == N > 5
Spec == Init /\ [][TRUE]_<<>>
====
