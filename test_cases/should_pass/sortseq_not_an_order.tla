---- MODULE sortseq_not_an_order ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
CONSTANT N, M, C
Seqn == [i \in 1..N |-> (i * M) % 97]
Init == x = 0
Next == x' = x
Inv == Len(SortSeq(Seqn, LAMBDA a, b : (a * b + C) % (M + 1) = 0)) = N
====
