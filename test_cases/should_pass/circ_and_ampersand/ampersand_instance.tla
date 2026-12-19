---- MODULE ampersand_instance ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE AmpersandBase
INSTANCE AmpersandBase
Init == x = 2 & 3
Next == UNCHANGED x
Inv == x = 7 /\ I!&(2, 3) = 7 /\ I!|(2, 3) = 6
====
