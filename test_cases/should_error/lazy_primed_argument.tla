---- MODULE lazy_primed_argument ----
EXTENDS Integers
VARIABLES x, y
a (+) b == b
Init == x = 1 /\ y = 0
Next == x = 1 /\ x' = 0 /\ y' = (TRUE (+) (6 \div x'))
InvTrue == TRUE
====
