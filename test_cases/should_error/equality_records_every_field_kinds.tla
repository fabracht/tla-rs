---- MODULE equality_records_every_field_kinds ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == ([zz |-> 1, aa |-> 1] = [zz |-> "a", aa |-> "a"]) = FALSE
====
