---- MODULE NestedExtendedMiddle ----
---- MODULE Leaf ----
Foo == 7
====
M == INSTANCE Leaf
Through == M!Foo
====
