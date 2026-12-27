---- MODULE nested_module_cycle ----
INSTANCE HoldsNested
VARIABLE x
Init == x = 1
Next == UNCHANGED x
====
