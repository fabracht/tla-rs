---- MODULE FilterOverBranch ----
EXTENDS Integers, FiniteSets
VARIABLE x
W[z \in IF x = 0 THEN {1, 2} ELSE Nat] == 0
Init == x = 0
Next == x' = 1 - x
Inv == 1 \in {s \in DOMAIN W : 1 \div (2 - s) = 1}
====
