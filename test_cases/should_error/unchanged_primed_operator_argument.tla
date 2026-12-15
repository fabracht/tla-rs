---- MODULE unchanged_primed_operator_argument ----
EXTENDS Naturals
VARIABLE x
Op(a) == a + 1
Init == x = 0
Next == x < 2 /\ x' = x + 1 /\ UNCHANGED Op(x')
====
