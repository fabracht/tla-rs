---- MODULE ConstantFunctions ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT S
VARIABLES a
Init == a = <<1000>>
Next == a' = a
Def == [1..1 -> Nat]
T == a \in S
====
