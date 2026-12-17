---- MODULE primed_instance_call_parameter ----
EXTENDS Naturals
VARIABLES x, y
I == INSTANCE PrimedIdent WITH r <- x
P(v) == INSTANCE PrimedStep WITH s <- v
Init == x = 0 /\ y = 0
Next == x < 3 /\ P(I!Ident)!Step /\ UNCHANGED y
Inv == x <= 3 /\ y <= 3
====
