---- MODULE NestedInstancedNamesViolated ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
w == 0
H == INSTANCE NestedInstancedNamesHolder WITH w <- x
Inv == H!V!Use = 1
====
