---- MODULE constraint_reads_generated ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1
Con == TLCGet("generated") < 3
====
