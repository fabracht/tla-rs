---- MODULE equality_assigns_right_prime ----
EXTENDS Naturals
VARIABLES x, y
Init == 0 = x /\ y = 0
Next == y < 3 /\ x + 1 = x' /\ y' = x' + y
Inv == <<x, y>> \in {<<0, 0>>, <<1, 1>>, <<2, 3>>}
====
