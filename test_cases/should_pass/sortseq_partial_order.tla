---- MODULE sortseq_partial_order ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = x
InvDivides == SortSeq(<<4, 3, 1, 2>>, LAMBDA a, b : b % a = 0 /\ a # b) = <<1, 4, 3, 2>>
InvNe == SortSeq(<<1, 2, 1>>, LAMBDA a, b : a # b) = <<2, 1, 1>>
====
