---- MODULE FilterOverItself ----
EXTENDS Integers
VARIABLE x
RECURSIVE S
S == IF x = 0 THEN S ELSE Nat
Init == x = 0
Next == x' = 1 - x
Inv == 1 \in {s \in S : s = 1}
====
