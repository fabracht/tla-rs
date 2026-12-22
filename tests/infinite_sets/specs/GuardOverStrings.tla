---- MODULE GuardOverStrings ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLE x
Id(f) == f
Init == x = 0
Next == \/ x = 0 /\ Id([s \in STRING |-> 5]) \in [STRING -> {1}] /\ x' = 1
        \/ x = 0 /\ Id([s \in STRING |-> 5]) \in [STRING -> {5}] /\ x' = 2
        \/ x = 2 /\ x' = x
Inv == x # 1
====
