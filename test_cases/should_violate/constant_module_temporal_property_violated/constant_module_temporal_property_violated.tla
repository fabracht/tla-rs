---- MODULE constant_module_temporal_property_violated ----
Live == <>(1 = 2)
Spec == (1 = 1) /\ [][TRUE]_<<>>
====
