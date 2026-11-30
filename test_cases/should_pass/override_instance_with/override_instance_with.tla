---- MODULE override_instance_with ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
INSTANCE OIWLib WITH N <- 5
Init == x = Val * 10 + LibN + Base * 100
Next == UNCHANGED x
Inv == x = 215
====
