---- MODULE NestedBesideFile ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
---- MODULE NestedLibrary ----
Ten == 7
====
I == INSTANCE NestedLibrary
Inv == I!Ten = 7
====
