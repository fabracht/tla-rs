---- MODULE init_recursive_variable_argument ----
EXTENDS Naturals
VARIABLE x
RECURSIVE R(_, _)
R(n, a) == IF n = 0 THEN a = 1 ELSE R(n - 1, a)
Init == R(3, x)
Next == UNCHANGED x
====
