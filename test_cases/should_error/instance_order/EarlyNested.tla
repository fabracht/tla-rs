---- MODULE EarlyNested ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
---- MODULE Leaf ----
Early == Ten
====
INSTANCE OrderLibrary
I == INSTANCE Leaf
Inv == I!Early = 10
====
