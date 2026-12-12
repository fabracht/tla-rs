---- MODULE equality_kinds_in_next ----
EXTENDS Integers
VARIABLE x
Init == x = [a |-> 0]
Next == x' = [x EXCEPT !.a = 1] /\ x'.a # "z"
Inv == TRUE
====
