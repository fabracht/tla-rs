---- MODULE equality_kinds_missed_tuple_order ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == ({<<1>>, <<0, 1>>} = {<<"a">>, <<9, 9>>}) = FALSE
====
