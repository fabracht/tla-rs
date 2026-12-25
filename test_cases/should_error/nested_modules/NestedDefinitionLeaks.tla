---- MODULE NestedDefinitionLeaks ----
EXTENDS Naturals
VARIABLE x
---- MODULE Leaf ----
Foo == 5
====
Init == x = Foo
Next == x' = x
Inv == x = 5
====
