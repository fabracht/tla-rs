---- MODULE sortseq_comparator_arity ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Init == x = 0
Next == x' = x
Inv == SortSeq(<<5>>, LAMBDA a : TRUE) = <<5>>
====
