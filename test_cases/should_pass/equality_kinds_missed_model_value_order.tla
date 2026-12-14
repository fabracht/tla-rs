---- MODULE equality_kinds_missed_model_value_order ----
EXTENDS Integers, Sequences
CONSTANTS M, N
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == ({<<2, M>>, <<1, 1>>} = {<<2, N>>, <<1, "a">>}) = FALSE
====
