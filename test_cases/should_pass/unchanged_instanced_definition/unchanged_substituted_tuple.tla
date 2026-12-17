---- MODULE unchanged_substituted_tuple ----
EXTENDS Naturals
VARIABLES f, q, c
I == INSTANCE UTup WITH a <- <<f, f[1], <<c>>, [k |-> c]>>, b <- q
Init == f = <<0, 0>> /\ q = 0 /\ c = 0
Next == \/ I!Step
        \/ c < 2 /\ c' = c + 1 /\ UNCHANGED <<f, q>>
Inv == q \in 0..1 /\ c \in 0..2
====
