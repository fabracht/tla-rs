---- MODULE string_equals_sequence ----
EXTENDS Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
InvEq == ("" = <<>>) = FALSE
====
