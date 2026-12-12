---- MODULE init_recursive_countdown ----
EXTENDS Integers
VARIABLES x, y
RECURSIVE R(_)
R(n) == IF n = 0 THEN x \in {0, 1} ELSE R(n - 1)
Init == R(100) /\ y = 0
Next == UNCHANGED <<x, y>>
====
