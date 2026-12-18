---- MODULE range_chain ----
EXTENDS Integers
VARIABLE x
S == 1..2..3
Init == x \in S
Next == UNCHANGED x
====
