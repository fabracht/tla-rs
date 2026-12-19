---- MODULE record_prefix ----
EXTENDS Integers, Sequences
VARIABLE x
r == [a |-> 1]
Init == x = 0
Next == UNCHANGED x
Inv == r!+(1, 2) = 3
====
