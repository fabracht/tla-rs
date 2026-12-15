---- MODULE unchanged_tuple_application ----
EXTENDS Naturals
VARIABLES x, f
Init == x = 0 /\ f = <<0, 0>>
Next == \E i \in 1..2 : f' \in [1..2 -> 0..1] /\ UNCHANGED <<x, f[i]>>
Inv == x = 0 /\ f /= <<1, 1>>
====
