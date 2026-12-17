---- MODULE MR ----
EXTENDS Naturals
VARIABLE r
J == INSTANCE MN WITH n <- r
Step == J!Lim /\ J!Bump
Hold == UNCHANGED r
====
