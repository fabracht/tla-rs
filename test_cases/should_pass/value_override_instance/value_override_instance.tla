---- MODULE value_override_instance ----
INSTANCE VOBase
VARIABLE x
Init == x = Twice
Next == x' = x
Inv == x = 2
====
