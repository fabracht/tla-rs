---- MODULE membership_operand_kinds_in_init ----
EXTENDS Integers
VARIABLE x
F == [i \in {1, 2} |-> i]
Init == x = 0 /\ ~(3 \in {F["a"]})
Next == UNCHANGED x
====
