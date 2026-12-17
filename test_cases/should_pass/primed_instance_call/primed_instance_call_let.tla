---- MODULE primed_instance_call_let ----
EXTENDS Naturals
VARIABLES x, y
I == INSTANCE PrimedIdent WITH r <- x
Init == x = 0 /\ y = 0
Next == x < 3 /\ I!LetIdent' = x + 1 /\ UNCHANGED y
Inv == x <= 3 /\ y <= 3
====
