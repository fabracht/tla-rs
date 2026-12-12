---- MODULE equality_string_with_sequence ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == ("" = <<>>) = FALSE
====
