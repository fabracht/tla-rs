---- MODULE higher_order_free_name ----
EXTENDS Naturals
VARIABLE x
Apply(Op(_), v) == Op(v)
Q(w) == \E i \in {5} : w' = w
Init == x = 0
Next == x < 2 /\ x' = x + 1
Prop == [][\E i \in {3} : Apply(Q, i)]_x
====
