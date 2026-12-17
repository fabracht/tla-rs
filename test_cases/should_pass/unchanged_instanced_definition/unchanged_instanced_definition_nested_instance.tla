---- MODULE unchanged_instanced_definition_nested_instance ----
EXTENDS Naturals
VARIABLES f, q, c
O == INSTANCE UYOuter WITH a <- f[1] + f[2], b <- c
Init == f = <<0, 0>> /\ q = 0 /\ c = 0
Next == \/ f' = f /\ O!Stay /\ q' = 1 - q
        \/ c < 2 /\ c' = c + 1 /\ UNCHANGED <<f, q>>
Inv == q \in 0..1 /\ c \in 0..2
====
