---- MODULE unchanged_expression_unassigned ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == UNCHANGED (x + y)
====
