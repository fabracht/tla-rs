---- MODULE ConstantEquality ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT S
VARIABLES a
Init == a = 1000
Next == a' = a
Def == {n \in Nat : n > 0}
T == S = 1..100
====
