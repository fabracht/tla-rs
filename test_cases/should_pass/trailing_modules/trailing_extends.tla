---- MODULE trailing_extends ----
EXTENDS Base
VARIABLE x
Spec == x = 0 /\ [][x < Limit /\ x' = x + 1]_x
Inv == x <= Limit
====
---- MODULE Base ----
EXTENDS Naturals
Limit == 3
====
