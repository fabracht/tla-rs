---- MODULE trailing_parse_error ----
EXTENDS Naturals
VARIABLE x
B == INSTANCE Broken
Spec == x = 0 /\ [][x < B!N /\ x' = x + 1]_x
====
---- MODULE Broken ----
EXTENDS Naturals
N == (1 +
====
