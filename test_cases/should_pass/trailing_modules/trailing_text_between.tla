---- MODULE trailing_text_between ----
EXTENDS Naturals
VARIABLE x
O == INSTANCE Other
Spec == x = 0 /\ [][x < O!N /\ x' = x + 1]_x
====
This is free text between modules; it is not TLA+ at all ((( MODULE junk
---- MODULE Other ----
N == 2
====
more trailing junk
