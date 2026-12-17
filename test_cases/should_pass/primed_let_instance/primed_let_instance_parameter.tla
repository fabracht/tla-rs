---- MODULE primed_let_instance_parameter ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE PrimedLetInner WITH y <- x
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ (LET F(a) == I!Eq(a) IN F(x))'
====
