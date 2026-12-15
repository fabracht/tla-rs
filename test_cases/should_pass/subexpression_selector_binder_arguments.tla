---- MODULE subexpression_selector_binder_arguments ----
EXTENDS Naturals
VARIABLE x
Holds(p) == p
Ap(F(_, _), y) == F(y, y)
Exists == Holds(\E a \in {1}, b \in {2} : a < b)!:
Forall == Holds(\A a, b \in {1} : a = b)!:
Lambda == Ap(LAMBDA a, b : a + b, x)!: = 2 * x
Nested == Holds(Holds(\E a \in {1}, b \in {2} : a < b)!: /\ x \in {0, 1})!:
Init == x = 0
Next == x' = 1 - x
====
