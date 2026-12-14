---- MODULE unchanged_then_eq ----
VARIABLE x
Step == UNCHANGED x = FALSE
Init == x = FALSE
Next == Step \/ UNCHANGED x
====
