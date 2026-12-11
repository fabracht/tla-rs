---- MODULE sortseq_named_comparator ----
EXTENDS Integers, Sequences, TLC
VARIABLE x
Lt(a, b) == a < b
Gt(a, b) == a > b
Sort(C(_, _), s) == SortSeq(s, C)
Init == x = 0
Next == x' = x
Inv1 == SortSeq(<<3, 1, 2>>, Lt) = <<1, 2, 3>>
Inv2 == Sort(Gt, <<3, 1, 2>>) = <<3, 2, 1>>
Inv3 == SortSeq(<<3, 1, 2>>, LAMBDA a, b : a < b) = <<1, 2, 3>>
====
