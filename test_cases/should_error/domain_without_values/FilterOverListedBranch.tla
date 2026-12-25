---- MODULE FilterOverListedBranch ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == 1 \in {s \in IF x = 0 THEN {1, 2} ELSE Nat \cap {1} : 1 \div (2 - s) = 1}
====
