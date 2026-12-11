---- MODULE selectseq_primed_test_recursive ----
EXTENDS Integers, Sequences, TLC
VARIABLES x, y
RECURSIVE KeepN(_, _, _)
KeepN(T(_), s, k) == IF k = 0 THEN SelectSeq(s, T) ELSE KeepN(T, s, k - 1)
RECURSIVE SortN(_, _, _)
SortN(C(_, _), s, k) == IF k = 0 THEN SortSeq(s, C) ELSE SortN(C, s, k - 1)
BigNext(n) == n > x'
LtNext(a, b) == a + x' < b
A == x < 3 /\ x' = x + 1 /\ y' = KeepN(BigNext, <<1, 2, 3, 4>>, 1)
B == x < 3 /\ x' = x + 1 /\ y' = SortN(LtNext, <<2, 1>>, 1)
Init == x = 0 /\ y = <<>>
Next == A
Inv == x < 2
====
