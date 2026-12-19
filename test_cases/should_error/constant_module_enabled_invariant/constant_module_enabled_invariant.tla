---- MODULE constant_module_enabled_invariant ----
Init == TRUE
Next == TRUE
Spec == Init /\ [][Next]_<<>>
Inv == ENABLED TRUE
ASSUME TRUE
====
