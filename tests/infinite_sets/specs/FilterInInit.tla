---- MODULE FilterInInit ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x
Init == x \in {n \in Nat : n < 5}
Next == x' \in {n \in Nat : n < 5}
T == x < 5
====
