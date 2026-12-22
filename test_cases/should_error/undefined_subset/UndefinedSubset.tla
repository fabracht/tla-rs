---- MODULE UndefinedSubset ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == ~(Nat \subset Nat)
====
