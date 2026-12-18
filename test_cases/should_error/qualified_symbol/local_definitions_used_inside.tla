---- MODULE local_definitions_used_inside ----
EXTENDS Integers, Sequences
VARIABLE x
I == INSTANCE LocalInfix
P(p) == INSTANCE LocalInfix
Init == x = 0
Next == UNCHANGED x
Inv == I!G /\ P(0)!G
====
