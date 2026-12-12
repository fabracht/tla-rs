---- MODULE equality_boolean_with_integer ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == (TRUE = 1) = FALSE
====
