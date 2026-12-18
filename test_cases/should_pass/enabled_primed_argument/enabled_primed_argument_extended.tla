---- MODULE enabled_primed_argument_extended ----
EXTENDS EnabledPrimedOperators
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ En(x')
====
