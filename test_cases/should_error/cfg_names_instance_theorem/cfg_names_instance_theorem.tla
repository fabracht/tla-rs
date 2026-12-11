---- MODULE cfg_names_instance_theorem ----
EXTENDS Naturals
VARIABLE x
INSTANCE M WITH K <- 3
Init == x = 0
Next == x' = x
====
