---- MODULE enabled_primed_argument_after_assignment ----
EXTENDS Naturals
VARIABLE x
Op(a) == ENABLED (x' = 0 /\ a = 0)
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ Op(x')
====
