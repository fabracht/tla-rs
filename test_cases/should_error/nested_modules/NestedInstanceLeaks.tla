---- MODULE NestedInstanceLeaks ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
---- MODULE Leaf ----
J == INSTANCE NestedErrorLibrary
====
Inv == J!Ten = 10
====
