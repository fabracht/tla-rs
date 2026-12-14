---- MODULE membership_string_set_kinds ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == (1 \in STRING) = FALSE
====
