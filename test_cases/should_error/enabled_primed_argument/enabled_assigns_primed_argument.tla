---- MODULE enabled_assigns_primed_argument ----
EXTENDS Naturals
VARIABLE x
Op(a) == ENABLED (x' = a)
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ Op(x')
====
