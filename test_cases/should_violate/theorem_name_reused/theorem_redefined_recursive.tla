---- MODULE theorem_redefined_recursive ----
EXTENDS Naturals
VARIABLE x
---- MODULE Inner ----
THEOREM R == TRUE
====
RECURSIVE R(_)
R(n) == IF n = 0 THEN TRUE ELSE ~R(n - 1)
Init == x = 0
Next == x' = (x + 1) % 3
Inv == R(x)
====
