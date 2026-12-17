---- MODULE primed_let_instance_enabled ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE PrimedLetInner WITH y <- x
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ (LET z == x IN I!En(z))'
====
