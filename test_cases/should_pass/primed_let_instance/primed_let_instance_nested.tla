---- MODULE primed_let_instance_nested ----
EXTENDS Naturals
VARIABLE x
I == INSTANCE PrimedLetInner WITH y <- x
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ (LET z == x IN LET w == z IN I!Eq(w))'
====
