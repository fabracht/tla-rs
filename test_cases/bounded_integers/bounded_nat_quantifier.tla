---- MODULE bounded_nat_quantifier ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == UNCHANGED x
InvAll == \A n \in Nat : n < 1000
====
