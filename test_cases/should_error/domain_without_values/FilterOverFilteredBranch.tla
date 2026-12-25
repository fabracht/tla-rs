---- MODULE FilterOverFilteredBranch ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x' = 1 - x
Inv == <<1, 1>> \in {s \in {u \in IF x = 0 THEN {<<1, 1>>, <<1, 2>>} ELSE {1} \X {1} : TRUE} : 1 \div (2 - s[2]) = 1}
====
