---- MODULE primed_enabled_E5 ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE EM WITH y <- x
Init == x = 0
Next == x < 4 /\ x' = x + 1 /\ (ENABLED I!Act)'
====
