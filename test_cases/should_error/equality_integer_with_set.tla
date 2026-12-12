---- MODULE equality_integer_with_set ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == (1 = {1}) = FALSE
====
