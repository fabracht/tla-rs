---- MODULE constant_module_init_through_definition ----
Yes == TRUE
Zeta == FALSE
ISpec == [][TRUE]_<<>>
Spec == /\ (Yes)
        /\ Zeta
        /\ ISpec
====
