---- MODULE constraint_reads_generation_stats ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 20 \/ x' = (x + 2) % 20
Con == TLCGet("distinct") < 2
====
