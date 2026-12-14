---- MODULE InvariantErrorLater ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Inv == IF x < 2 THEN TRUE ELSE x \div 0 = 1
====
