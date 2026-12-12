---- MODULE membership_seq_kinds ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == ("ab" \in Seq({"a", "b"})) = FALSE
====
