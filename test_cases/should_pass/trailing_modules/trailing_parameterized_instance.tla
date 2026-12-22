---- MODULE trailing_parameterized_instance ----
EXTENDS Naturals
VARIABLE x
P(k) == INSTANCE Bound WITH v <- x
Spec == x = 0 /\ [][x < 4 /\ x' = x + 1]_x
Inv == P(5)!Ok
====
---- MODULE Bound ----
EXTENDS Naturals
CONSTANT k
VARIABLE v
Ok == v <= k
====
