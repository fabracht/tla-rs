---- MODULE equality_sequence_with_set ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == (<<>> = {}) = FALSE
====
