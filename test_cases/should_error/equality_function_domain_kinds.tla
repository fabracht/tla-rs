---- MODULE equality_function_domain_kinds ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == ([i \in {1} |-> 0] = [a |-> 0]) = FALSE
====
