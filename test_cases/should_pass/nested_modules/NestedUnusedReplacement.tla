---- MODULE NestedUnusedReplacement ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Replacement == 50
---- MODULE Unused ----
INSTANCE NestedLibrary
E == Ten
====
Inv == Replacement = 50
====
