---- MODULE equality_set_with_integer ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == ({1} = 1) = FALSE
====
