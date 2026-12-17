---- MODULE primed_instance_call_membership ----
EXTENDS Naturals
VARIABLES x, y
I == INSTANCE PrimedIdent WITH r <- x
Init == x = 0 /\ y = 0
Next == \/ x < 3 /\ I!Ident' \in {x + 1, x + 2} /\ UNCHANGED y
        \/ x < 3 /\ y < 2 /\ y' = y + 1 /\ UNCHANGED I!Ident
Inv == x <= 5 /\ y <= 3
====
