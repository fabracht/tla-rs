---- MODULE M1 ----
EXTENDS Naturals
VARIABLE s
Step == s < 3 /\ s' = s + 1
Keep == UNCHANGED s
====
