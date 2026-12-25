---- MODULE NestedLetOnly ----
EXTENDS Naturals
VARIABLE x
---- MODULE Limits ----
Two == 2
====
Init == x = 0
Next == x' = 1 - x
Inv == x < LET L == INSTANCE Limits IN L!Two
====
