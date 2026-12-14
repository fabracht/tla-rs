---- MODULE higher_order_inner_binder ----
EXTENDS Naturals
VARIABLE x
Apply(Op(_), v) == Op(v)
Q(w) == \E v \in {w} : v' = v
Init == x = 0
Next == x < 2 /\ x' = x + 1
Prop == [][Apply(Q, x)]_x
====
