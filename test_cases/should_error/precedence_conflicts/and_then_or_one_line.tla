---- MODULE and_then_or_one_line ----
EXTENDS Integers
VARIABLES n, s
Step == n = 0 /\ s' = 1 \/ s' = 2 /\ n' = 1
Init == n = 0 /\ s = 0
Next == Step \/ UNCHANGED <<n, s>>
====
