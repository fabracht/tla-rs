---- MODULE AbsM ----
EXTENDS Naturals
VARIABLES y, w
ANext == w' = (w + 1) % 3 /\ y' = y
====
