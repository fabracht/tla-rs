---- MODULE init_recursive_equality ----
EXTENDS Integers
VARIABLES x, y
RECURSIVE Eq(_, _)
Eq(a, b) == a = b
Init == Eq(x, 0) /\ y \in {1, 2}
Next == UNCHANGED <<x, y>>
====
