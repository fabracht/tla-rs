---- MODULE membership_function_set_kinds ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == 1 \notin [{1} -> {1}]
====
