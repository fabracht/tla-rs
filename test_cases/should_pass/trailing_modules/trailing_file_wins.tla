---- MODULE trailing_file_wins ----
EXTENDS Naturals
VARIABLE x
O == INSTANCE TrailingShadowed
Spec == x = 0 /\ [][x < O!N /\ x' = x + 1]_x
====
---- MODULE TrailingShadowed ----
N == 2
====
