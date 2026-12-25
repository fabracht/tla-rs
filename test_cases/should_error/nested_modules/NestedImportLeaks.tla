---- MODULE NestedImportLeaks ----
EXTENDS Naturals
VARIABLE x
---- MODULE Leaf ----
INSTANCE NestedErrorLibrary
====
Init == x = Ten
Next == x' = x
Inv == x = 10
====
