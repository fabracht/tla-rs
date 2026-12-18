---- MODULE AbsP ----
EXTENDS Naturals
CONSTANT C
VARIABLES y, w
ANext == w' = w + C /\ y' = y
====
