---- MODULE selectseq_named_test ----
EXTENDS Integers, Sequences
VARIABLE x
IsEven(n) == n % 2 = 0
Big(n) == n > x
Keep(T(_), s) == SelectSeq(s, T)
M == INSTANCE SSLib
Init == x = 2
Next == x' = x
Inv1 == SelectSeq(<<1, 2, 3, 4>>, IsEven) = <<2, 4>>
Inv2 == SelectSeq(<<1, 2, 3, 4>>, Big) = <<3, 4>>
Inv3 == Keep(IsEven, <<5, 6>>) = <<6>>
Inv4 == SelectSeq(<<1, 2, 3>>, M!Odd) = <<1, 3>>
Inv5 == SelectSeq(<<1, 2, 3>>, LAMBDA n : n > 1) = <<2, 3>>
Inv6 == LET Small(n) == n < 2 IN SelectSeq(<<1, 2, 3>>, Small) = <<1>>
====
