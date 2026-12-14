---- MODULE equality_model_values_in_tlc_order ----
EXTENDS Integers, Sequences
CONSTANTS M, N
VARIABLE x
Init == x = 0
Next == UNCHANGED x
Inv == ({<<2, M>>, <<1, 1>>} = {<<2, N>>, <<1, "a">>}) = FALSE
====
