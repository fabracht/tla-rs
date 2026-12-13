---- MODULE membership_record_set_kinds ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == 1 \notin [a : {1}]
====
