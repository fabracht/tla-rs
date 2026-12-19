---- MODULE undeclared_instance ----
EXTENDS Integers, Sequences
VARIABLE x

Init == x = 0
Next == UNCHANGED x
Inv == Nope!+(1, 2) = 3
====
