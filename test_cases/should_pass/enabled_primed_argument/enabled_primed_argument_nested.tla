---- MODULE enabled_primed_argument_nested ----
EXTENDS Naturals
VARIABLE x
Op(a) == ENABLED (a = 1 /\ x' = 0)
Op2(b) == Op(b)
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ Op2(x')
====
