---- MODULE tuple_binder_with_names ----
EXTENDS Naturals
VARIABLE x
MapTupleFirst == {p + q + r : <<p, q>>, r \in {<<1, 2>>}}
MapTupleLast == {p + q + r : r, <<p, q>> \in {<<1, 2>>}}
FnTupleFirst == [<<p, q>>, r \in {<<1, 2>>} |-> 1]
ForallTupleFirst == \A <<p, q>>, r \in {<<1, 2>>} : TRUE
ExistsTupleLast == \E r, <<p, q>> \in {<<1, 2>>} : TRUE
Alone == {p + q + r : <<p, q>> \in {<<1, 2>>}, r \in 1..2} = {4, 5}
Init == x = 0
Next == x' = x
====
