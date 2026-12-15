---- MODULE unchanged_tuple_of_index ----
EXTENDS Naturals
VARIABLES f, x
Init == f = <<0, 0>> /\ x = 0
Next == f' \in {<<a, b>> : a \in 0..1, b \in 0..1} /\ UNCHANGED <<f[1], x>>
Inv == f[1] = 0
====
