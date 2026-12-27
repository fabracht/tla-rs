---- MODULE nested_paths_cycle ----
J == INSTANCE HoldsMany
VARIABLE x
Init == x = 1
Next == UNCHANGED x
====
