---- MODULE constant_override_instanced ----
EXTENDS Naturals
CONSTANT N
VARIABLE x
INSTANCE COILib WITH N <- 5
Init == x = Val * 10 + LibN + Base * 100
Next == UNCHANGED x
Inv == x = 215
====
