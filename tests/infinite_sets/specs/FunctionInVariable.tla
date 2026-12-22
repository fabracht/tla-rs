---- MODULE FunctionInVariable ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES f
Init == f = [n \in Nat |-> 0]
Next == f' = f
T == f[5] = 0
====
