---- MODULE membership_union_operand_kinds ----
EXTENDS Integers, Sequences
VARIABLE x
F == [i \in {1, 2} |-> {i}]
Init == x = 0 /\ ~(<<"a">> \in Seq({1}) \cup F["a"])
Next == UNCHANGED x
====
