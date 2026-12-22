---- MODULE Registers ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES a
Init == a = 1000 /\ TLCSet(1, {n \in Nat : n > 5})
Next == a' = a
T == 1000 \in TLCGet(1)
====
