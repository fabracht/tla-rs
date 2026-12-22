---- MODULE NestedUnused ----
EXTENDS Naturals
VARIABLE x
---- MODULE Unused ----
CONSTANT c
VARIABLE y
ASSUME FALSE
Inv == FALSE
Init == y = c
====
---- MODULE Used ----
ASSUME FALSE
Foo == 7
====
Init == x = 0
Next == x' = (x + 1) % 3
I == INSTANCE Used
Inv == I!Foo = 7
====
