---- MODULE module_scoped_nearest_copy ----
VARIABLES v
I == INSTANCE MSNUse
Init == v = <<I!UseUse, I!UseHold, I!Num>>
Next == UNCHANGED v
AsTLC == v = <<6, 6, 6>>
====
