---- MODULE NestedRedefinition ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Foo == 1
---- MODULE Leaf ----
Foo == 7
====
I == INSTANCE Leaf
Inv == I!Foo = 7
====
