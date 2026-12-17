---- MODULE primed_instance_call_except ----
EXTENDS Naturals
VARIABLES x, y
I == INSTANCE PrimedIdent WITH r <- x
Init == x = [i \in {1, 2} |-> 0] /\ y = 0
Next == x[1] < 3 /\ I!Ident' = [I!Ident EXCEPT ![1] = @ + 1] /\ UNCHANGED y
Inv == x[1] <= 3 /\ x[2] = 0
====
