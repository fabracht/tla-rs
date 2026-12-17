---- MODULE primed_let_operator_two_parameters ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == /\ x < 3
        /\ x' = x + 1
        /\ y' \in 0..10
        /\ (LET z == y IN LET f(a, x0) == a + z + x0 IN f(x, 1))' = 6
Inv == x = 0 \/ y = 5 - x
====
