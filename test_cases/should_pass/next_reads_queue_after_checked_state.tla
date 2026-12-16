---- MODULE next_reads_queue_after_checked_state ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x < 2 /\ \E i \in {1, 2, 3} :
            /\ x' = x + i
            /\ Assert(x # 0 \/ i = 1 \/ TLCGet("queue") = i - 1, <<"queue", i, TLCGet("queue")>>)
Inv == TLCGet("level") >= 0
====
