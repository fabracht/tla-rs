---- MODULE unchanged_let_tuple ----
EXTENDS Naturals
VARIABLES f, q, c
s == f[1]
Init == f = <<0, 0>> /\ q = 0 /\ c = 0
Next == \/ LET v == <<f, s, c, [k |-> c]>> IN q' = 1 - q /\ UNCHANGED v
        \/ c < 2 /\ c' = c + 1 /\ UNCHANGED <<f, q>>
Inv == q \in 0..1 /\ c \in 0..2
====
