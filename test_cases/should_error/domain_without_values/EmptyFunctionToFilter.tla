---- MODULE EmptyFunctionToFilter ----
EXTENDS Integers
VARIABLE x
S == {s \in IF x = 0 THEN {1, 2} ELSE Nat : 1 \div (2 - s) = 1}
Init == x = 0
Next == x' = 1 - x
Inv == <<>> \in [{} -> S]
====
