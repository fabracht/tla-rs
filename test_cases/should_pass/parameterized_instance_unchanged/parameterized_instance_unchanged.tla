---- MODULE parameterized_instance_unchanged ----
EXTENDS Naturals
VARIABLES q, s
P(v) == INSTANCE HU WITH x <- v
Init == q = 0 /\ s = 0
Next == q < 2 /\ q' = q + 1 /\ s' \in {0, 1} /\ P(s)!Hold
Inv == s = 0
====
