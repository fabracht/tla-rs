---- MODULE constraint_reads_queue ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x \in {0, 1}
Next == x' = x + 1 \/ x' = x + 3
Con == x < 5 /\ (x = 4 => TLCGet("queue") # 1)
Inv == x = 4 => TLCGet("level") = 2
====
