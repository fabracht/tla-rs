---- MODULE ConstantProduct ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT S
VARIABLES a
Init == a = <<1000,1>>
Next == a' = a
Def == Nat \X Nat
T == a \in S
====
