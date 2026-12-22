---- MODULE ConstantSequences ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT S, T, U
VARIABLES a
Init == a = 1000
Next == a' = 1001 - a
Def == Seq(Nat)
DT == [ {1} -> Nat ]
DU == Nat \X Nat
TypeOK == <<a>> \in S /\ <<a>> \in T /\ <<a,a>> \in U
====
