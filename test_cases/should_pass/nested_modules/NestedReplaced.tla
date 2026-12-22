---- MODULE NestedReplaced ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Base == 1
---- MODULE Leaf ----
Foo == Base + 1
====
I == INSTANCE Leaf
Five == 5
Inv == I!Foo = 6
====
