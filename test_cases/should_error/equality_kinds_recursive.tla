---- MODULE equality_kinds_recursive ----
EXTENDS Integers
VARIABLE x
f[n \in 0..2] == IF n = 0 THEN 0 ELSE IF f[n - 1] = "a" THEN 1 ELSE 2
Init == x = 0
Next == UNCHANGED x
Inv == f[2] = 2
====
