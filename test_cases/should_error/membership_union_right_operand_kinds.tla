---- MODULE membership_union_right_operand_kinds ----
EXTENDS Integers, Sequences
VARIABLE x
F == [i \in {1, 2} |-> {i}]
Init == x = 0 /\ (<<1>> \in Seq({1}) \cup F["a"])
Next == UNCHANGED x
====
