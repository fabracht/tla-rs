---- MODULE sortseq_comparator_error_later ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
CONSTANT N, M, K
Lt(a, b) == a < b
Seqn == [i \in 1..N |-> IF i % K = 0 THEN "s" ELSE (i * M) % 97]
Init == x = 0
Next == x' = x
Inv == Len(SortSeq(Seqn, Lt)) = N
====
