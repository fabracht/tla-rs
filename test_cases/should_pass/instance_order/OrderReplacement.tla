---- MODULE OrderReplacement ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Foo == 1
Early == Foo
INSTANCE OrderLibrary
Inv == Early = 10
====
