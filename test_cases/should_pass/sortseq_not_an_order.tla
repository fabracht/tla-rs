---- MODULE sortseq_not_an_order ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
CONSTANT N, M, C
Seqn == [i \in 1..N |-> (i * M) % 97]
Init == x = 0
Next == x' = x
Inv == SortSeq(Seqn, LAMBDA a, b : (a * b + C) % (M + 1) = 0) = <<42, 36, 30, 24, 18, 12, 6, 2, 4, 8, 10, 14, 16, 20, 22, 26, 28, 32, 34, 38, 40>>
====
