---- MODULE primed_let_operator_value ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == /\ x < 3
        /\ x' = x + 1
        /\ y' \in 0..10
        /\ (LET f(a) == a + x IN f(y))' = 2 * x + 1
Inv == y = 0 \/ y = x
====
