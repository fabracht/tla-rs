---- MODULE domain_then_range ----
EXTENDS Naturals
VARIABLE x
S == DOMAIN <<1>> .. 2
Init == x \in S
Next == UNCHANGED x
====
