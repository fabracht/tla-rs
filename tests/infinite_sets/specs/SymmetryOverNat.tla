---- MODULE SymmetryOverNat ----
EXTENDS Integers, TLC
CONSTANT P
VARIABLE x
Symmetric == {[p \in P |-> p], [n \in Nat |-> n]}
Init == x \in P
Next == UNCHANGED x
====
