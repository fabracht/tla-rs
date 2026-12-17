---- MODULE primed_instance_call_nested ----
EXTENDS Naturals
VARIABLES x, y
I == INSTANCE PrimedNest WITH r <- x
Init == x = 0 /\ y = 0
Next == x < 3 /\ I!Ident' = I!Ident + 1 /\ I!K!Ident' = x + 1 /\ UNCHANGED y
Inv == x <= 3 /\ y <= 3
====
