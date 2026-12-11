---- MODULE constraint_reads_diameter ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1
Con == TLCGet("diameter") > 0 /\ x < 3
====
