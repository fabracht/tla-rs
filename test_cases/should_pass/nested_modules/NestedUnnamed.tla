---- MODULE NestedUnnamed ----
EXTENDS Naturals
VARIABLE x
---- MODULE Leaf ----
Foo == 5
One == INSTANCE NestedLibrary
====
INSTANCE Leaf
Init == x = Foo
Next == x' = x
Inv == x = 5 /\ One!Ten = 10
====
