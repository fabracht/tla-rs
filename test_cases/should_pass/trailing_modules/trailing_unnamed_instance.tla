---- MODULE trailing_unnamed_instance ----
EXTENDS Naturals
VARIABLE y
INSTANCE Counter
Spec == y = 0 /\ [][y' = (y + 1) % 3]_y
Inv == TypeOK
====
---- MODULE Counter ----
EXTENDS Naturals
VARIABLE y
TypeOK == y \in 0..2
====
