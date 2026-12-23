---- MODULE RecursiveOverSubsets ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES S
f[T \in SUBSET {1,2000}] == IF T \ {n \in Nat : n > 5} = {} THEN 0 ELSE 1
Init == S = {1}
Next == S' = {2000}
T == S = {2000} => f[S] = 0
====
