---- MODULE equality_kinds_in_init ----
EXTENDS Integers
VARIABLE x
Init == x = [a |-> 0] /\ x.a # "z"
Next == UNCHANGED x
Inv == TRUE
====
