---- MODULE InvariantError ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == x \div 0 = 1
====
