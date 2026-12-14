---- MODULE membership_operand_kinds_in_next ----
EXTENDS Integers
VARIABLE x
F == [i \in {1, 2} |-> {i}]
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ ~(x' - 1 \in F[IF x = 1 THEN "a" ELSE 2])
Inv == x < 2
====
