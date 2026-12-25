---- MODULE NestedThroughInstance ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
INSTANCE NestedErrorMiddle
I == INSTANCE Leaf
Inv == I!Foo = 7
====
