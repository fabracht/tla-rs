---- MODULE selectseq_test_arity ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = x
Inv == SelectSeq(<<>>, LAMBDA a, b : TRUE) = <<>>
====
