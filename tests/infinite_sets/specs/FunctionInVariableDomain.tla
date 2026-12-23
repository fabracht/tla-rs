---- MODULE FunctionInVariableDomain ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES f
Init == f = [n \in Nat |-> 0]
Next == f' = [f EXCEPT ![1] = 1 - @]
T == DOMAIN f = 0..100
====
