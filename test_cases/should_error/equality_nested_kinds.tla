---- MODULE equality_nested_kinds ----
EXTENDS Integers, Sequences
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == ([f |-> "a"] = [f |-> 1]) = FALSE
====
