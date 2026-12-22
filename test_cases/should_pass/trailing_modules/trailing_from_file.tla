---- MODULE trailing_from_file ----
EXTENDS Naturals
VARIABLE x
L == INSTANCE TrailingFromFileLib
Spec == x = 0 /\ [][x < L!N /\ x' = x + 1]_x
====
---- MODULE TrailingHelper ----
M == 3
====
