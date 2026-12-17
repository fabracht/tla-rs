---- MODULE unchanged_instanced_definition_record ----
EXTENDS Naturals
VARIABLES f, q, c
R == INSTANCE UYDef WITH y <- f[1] + f[2], z <- c
Init == f = <<0, 0>> /\ q = 0 /\ c = 0
Next == \/ f' = f /\ c' = c /\ R!IdleRec /\ q' = 1 - q
        \/ c < 2 /\ c' = c + 1 /\ UNCHANGED <<f, q>>
Inv == q \in 0..1 /\ c \in 0..2
====
