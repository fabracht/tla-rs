---- MODULE NestedExtended ----
EXTENDS Naturals, NestedExtendedMiddle
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
INSTANCE Leaf
I == INSTANCE Leaf
Inv == Foo = 7 /\ I!Foo = 7 /\ Through = 7
====
