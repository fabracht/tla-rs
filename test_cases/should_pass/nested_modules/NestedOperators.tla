---- MODULE NestedOperators ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = x
a ## b == 0
O == INSTANCE NestedOperatorsOuter
P(q) == INSTANCE NestedOperatorsOuter
Inv == /\ O!T(1)!G = 12 /\ O!U!G = 12
       /\ P(1)!T(1)!G = 12 /\ P(1)!U!G = 12
====
