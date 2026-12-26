---- MODULE sequence_operator_primed ----
EXTENDS Naturals, Sequences, TLC
VARIABLES x, y
Big(v) == v > x
Before(a, b) == IF x = 1 THEN a > b ELSE a < b
Kept(s) == SelectSeq(s, Big)
Sorted(s, Op(_, _)) == SortSeq(s, Op)
Init == x = 0 /\ y = <<>>
Next == /\ x < 2
        /\ x' = x + 1
        /\ y' = <<SelectSeq(<<1, 2, 3>>, Big)', Kept(<<1, 2, 3>>)',
                  SortSeq(<<2, 3, 1>>, Before)', Sorted(<<2, 3, 1>>, Before)'>>
InvValues == CASE x = 0 -> y = <<>>
               [] x = 1 -> y = <<<<2, 3>>, <<2, 3>>, <<3, 2, 1>>, <<3, 2, 1>>>>
               [] x = 2 -> y = <<<<3>>, <<3>>, <<1, 2, 3>>, <<1, 2, 3>>>>
====
