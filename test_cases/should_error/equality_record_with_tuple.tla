---- MODULE equality_record_with_tuple ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == ([a |-> 1] = <<1>>) = FALSE
====
