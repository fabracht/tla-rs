---- MODULE lazy_argument_not_captured ----
EXTENDS Integers
VARIABLE x
Op(a) == LET G(z) == z + a IN G(1)
Init == x = 0
Next == UNCHANGED x
InvCaptured == \A z \in {0} : Op(1 \div z) = 2
====
