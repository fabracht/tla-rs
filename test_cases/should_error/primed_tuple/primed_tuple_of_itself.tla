---- MODULE primed_tuple_of_itself ----
EXTENDS Naturals
VARIABLES a, b
Init == a = 0 /\ b = 0
Next == b < 2 /\ <<a, b>>' = <<a, b>>
====
