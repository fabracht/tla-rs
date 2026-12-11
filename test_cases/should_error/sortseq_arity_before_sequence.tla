---- MODULE sortseq_arity_before_sequence ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = x
Inv == SortSeq(<<1>> \o 3, LAMBDA a : TRUE) = <<>>
====
