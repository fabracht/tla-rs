---- MODULE UTup ----
EXTENDS Naturals
VARIABLES a, b
Step == b' = 1 - b /\ UNCHANGED a
====
