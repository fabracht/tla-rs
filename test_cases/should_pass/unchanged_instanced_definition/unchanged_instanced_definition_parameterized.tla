---- MODULE unchanged_instanced_definition_parameterized ----
EXTENDS Naturals
VARIABLES f, q, c
P(i) == INSTANCE UYDef WITH y <- f[i] + f[3 - i], z <- c
Init == f = <<0, 0>> /\ q = 0 /\ c = 0
Next == \/ f' = f /\ P(1)!Idle /\ q' = 1 - q
        \/ c < 2 /\ c' = c + 1 /\ UNCHANGED <<f, q>>
Inv == q \in 0..1 /\ c \in 0..2
====
