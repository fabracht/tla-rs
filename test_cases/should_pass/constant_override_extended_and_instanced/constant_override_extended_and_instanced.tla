---- MODULE constant_override_extended_and_instanced ----
EXTENDS Naturals, COEIBase
VARIABLE x
I == INSTANCE COEIBase WITH N <- 5
Init == x = Val * 10 + I!Val
Next == UNCHANGED x
Inv == x = 22
====
