---- MODULE ConstantIntersection ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT S
VARIABLES a
Init == a = 1000
Next == a' = a
Def == {n \in Nat : n > 0}
T == {a} \cap S = {1000} /\ a \in S \cup {0}
====
