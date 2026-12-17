---- MODULE primed_instance_call_substitution ----
EXTENDS Naturals
VARIABLES x, y
I == INSTANCE PrimedIdent WITH r <- x
J == INSTANCE PrimedStep WITH s <- I!Ident
Init == x = 0 /\ y = 0
Next == x < 3 /\ J!Step /\ UNCHANGED y
Inv == x <= 3 /\ y <= 3
====
