---- MODULE primed_instance_call_unnamed ----
EXTENDS Naturals
VARIABLES x, y
INSTANCE PrimedIdent WITH r <- x
Init == x = 0 /\ y = 0
Next == x < 3 /\ Ident' = x + 1 /\ UNCHANGED y
Inv == x <= 3 /\ y <= 3
====
