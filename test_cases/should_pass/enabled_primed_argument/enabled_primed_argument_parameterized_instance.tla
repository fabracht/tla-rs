---- MODULE enabled_primed_argument_parameterized_instance ----
EXTENDS Naturals
VARIABLE x
I(v) == INSTANCE EnabledPrimedInner WITH x <- v
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ I(x)!En(x')
====
