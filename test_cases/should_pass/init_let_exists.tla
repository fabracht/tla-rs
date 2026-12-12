---- MODULE init_let_exists ----
EXTENDS Integers
VARIABLES x
Init == LET k == 3 IN \E i \in 1..k : x = i * k
Next == UNCHANGED x
====
