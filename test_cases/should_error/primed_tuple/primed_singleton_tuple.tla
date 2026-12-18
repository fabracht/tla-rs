---- MODULE primed_singleton_tuple ----
EXTENDS Naturals
VARIABLES a, b
Init == a = 0 /\ b = 0
Next == b < 2 /\ <<a>>' = <<1>> /\ b' = b + 1
====
