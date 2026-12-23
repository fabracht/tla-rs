---- MODULE View ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES a
Init == a = 98
Next == a < 104 /\ a' = a+1
V == {n \in Nat : n > a}
T == a < 103
====
