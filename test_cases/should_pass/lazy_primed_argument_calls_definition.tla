---- MODULE lazy_primed_argument_calls_definition ----
EXTENDS Integers
VARIABLES x, y
RECURSIVE Half(_)
Half(n) == IF n > 100 THEN Half(n - 1) ELSE n \div 2
RECURSIVE Pick(_, _, _)
Pick(c, a, b) == IF c THEN a ELSE b
Init == x = 1 /\ y = 0
Next == x' = 1 - x /\ y' = Pick(x' = 1, Half(6 \div x'), 0)
InvPrimed == y \in {0, 3}
====
