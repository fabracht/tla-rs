---- MODULE WM ----
EXTENDS Naturals
CONSTANT _\preceq_, Bot
Ok == 1 \preceq 2 /\ ~(2 \preceq 1)
Mix == 1 + 1 \preceq 3 /\ (Bot \preceq 0 \/ TRUE)
====
