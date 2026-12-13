---- MODULE membership_interval_kinds ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == "a" \notin 1..3
====
