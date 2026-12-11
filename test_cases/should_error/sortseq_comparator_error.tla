---- MODULE sortseq_comparator_error ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = x
Inv == SortSeq(<<3, 1, 2>>, LAMBDA a, b : a < "x") = <<1>>
====
