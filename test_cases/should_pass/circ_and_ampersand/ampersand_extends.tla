---- MODULE ampersand_extends ----
EXTENDS AmpersandBase
VARIABLE x
Init == x = 2 & 3 | 1
Next == UNCHANGED x
Inv == x = 9
====
