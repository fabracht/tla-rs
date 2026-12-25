---- MODULE NestedImportHidden ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
---- MODULE Library ----
Foo == 1
====
INSTANCE Library
---- MODULE Nested ----
INSTANCE Library
Bar == Foo
====
I == INSTANCE Nested
Inv == I!Foo = 1
====
