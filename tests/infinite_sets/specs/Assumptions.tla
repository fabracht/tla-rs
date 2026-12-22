---- MODULE Assumptions ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT S
VARIABLES a
ASSUME S \subseteq Nat /\ S \in SUBSET Nat /\ S \subseteq Nat \ {0}
ASSUME \A n \in S : n \in Nat
ASSUME 1000 \in {n \in Nat : n > 5}
ASSUME LET B == {n \in Nat : n > 5} IN 1000 \in B
Init == a = 1000
Next == a' = 1001 - a
T == a \in S
====
