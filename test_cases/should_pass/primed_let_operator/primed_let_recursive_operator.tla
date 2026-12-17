---- MODULE primed_let_recursive_operator ----
EXTENDS Naturals
VARIABLES x
Init == x = 0
Next == /\ x < 4
        /\ x' = x + 1
        /\ (LET RECURSIVE s(_) s(n) == IF n = 0 THEN 0 ELSE n + s(n - 1) IN s(x))' < 7
====
