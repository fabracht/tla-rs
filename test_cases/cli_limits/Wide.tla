---- MODULE Wide ----
EXTENDS Naturals
VARIABLE x
Init == x \in 0..20000
Next == UNCHANGED x
InvBound == x <= 20000
====
