---- MODULE constant_module_land_bullet_init_temporal_property ----
Holds == 1 = 1
Live == <>Holds
Spec ==
  /\ Holds
  \land [][TRUE]_<<>>
====
