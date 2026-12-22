---- MODULE NestedMiddle ----
EXTENDS Naturals
VARIABLE y
CONSTANT k
LOCAL INSTANCE NestedLibrary
Add(a) == a + y + k
---- MODULE Leaf ----
Foo == Add(Ten)
Step == ENABLED (y' = y + 1)
Move == y' = Foo
====
I == INSTANCE Leaf
Bar == I!Foo
Enabled == ENABLED I!Move
====
