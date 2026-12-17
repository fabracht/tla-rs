---- MODULE primed_let_instance_argument ----
EXTENDS Naturals
VARIABLE x
P(a) == INSTANCE PrimedLetParam WITH k <- a, y <- x
Init == x = 0
Next == x < 1 /\ x' = x + 1 /\ (LET z == x IN P(z)!Val = 2 * x)'
====
