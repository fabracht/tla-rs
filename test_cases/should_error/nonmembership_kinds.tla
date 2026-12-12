---- MODULE nonmembership_kinds ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == (1 \notin {"a", "b"}) = TRUE
====
