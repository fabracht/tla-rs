---- MODULE SameNameViolated ----
EXTENDS Naturals, SameNameOther, SameNameMiddle
VARIABLE n
Init == n = 0
Next == n < Max /\ n' = n + 1
Inv == n <= 1
====
