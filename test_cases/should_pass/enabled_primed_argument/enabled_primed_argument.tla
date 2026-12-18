---- MODULE enabled_primed_argument ----
EXTENDS Naturals
VARIABLE x
Op(a) == ENABLED (a = 1 /\ x' = 0)
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ Op(x')
====
