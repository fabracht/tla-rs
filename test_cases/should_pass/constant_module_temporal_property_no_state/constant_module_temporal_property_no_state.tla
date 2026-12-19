---- MODULE constant_module_temporal_property_no_state ----
Live == <>(1 = 2)
Safe == [](1 = 2)
Spec == (1 = 2) /\ [][TRUE]_<<>>
====
