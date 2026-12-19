---- MODULE constant_module_box_property_violated ----
Safe == [](1 = 2)
Spec == (1 = 1) /\ [][TRUE]_<<>>
====
