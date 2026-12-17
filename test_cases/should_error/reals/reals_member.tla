---- MODULE reals_member ----
EXTENDS Reals
VARIABLE x
Init == x = 1
Next == UNCHANGED x
Inv == x \in Real
====
