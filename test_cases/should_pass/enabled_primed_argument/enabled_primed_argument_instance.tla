---- MODULE enabled_primed_argument_instance ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE EnabledPrimedInner
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ I!En(x')
====
