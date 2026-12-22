---- MODULE ConstantRecords ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT S
VARIABLES a
Init == a = [v |-> 1000]
Next == a' = a
Def == [v : Nat]
T == a \in S
====
