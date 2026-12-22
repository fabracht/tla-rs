---- MODULE ConstantFilter ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT S
VARIABLES a
Init == a = 1000
Next == a' = 1001 - a
Def == {n \in Nat : n > 0}
TypeOK == a \in S /\ {a} \in SUBSET S
====
