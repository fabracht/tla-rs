---- MODULE NextLetName ----
EXTENDS Naturals
VARIABLE x
Up(v) == x < 9 /\ x' = v
Dn(v) == x > 9 /\ x' = v
Init == x = 1
Next == LET k == x + 1 IN Up(k) \/ Dn(k)
Inv == x < 3
====
