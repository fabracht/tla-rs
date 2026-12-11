---- MODULE constraint_reads_state_level ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {0, 10}
Next == x < 12 /\ x' = x + 1
Con == TLCGet("level") > 0 /\ x < 12
====
