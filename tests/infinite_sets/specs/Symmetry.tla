---- MODULE Symmetry ----
EXTENDS Integers, Sequences, FiniteSets, TLC
CONSTANT P
VARIABLES a, o
B == {n \in Nat : n > 5}
Init == a = [p \in P |-> 1000] /\ o \in P
Next == \E p \in P : a[p] \in (B \cup P) \cap (Nat \cup P) /\ a' = [a EXCEPT ![p] = IF @ \in B \cup {0} THEN 3 ELSE 1000] /\ o' = p
T == \A p \in P : a[p] \in Nat \cup P /\ o \in P \cup Nat
S == Permutations(P)
====
