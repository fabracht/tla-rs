---- MODULE init_instance_parameter ----
EXTENDS Naturals
VARIABLES x, y
I == INSTANCE InitInstanceOp WITH z <- x
Init == /\ y \in {1, 2}
        /\ \E n \in {1} : I!Op(y)
Next == UNCHANGED <<x, y>>
Inv == ~(x = 2 /\ y = 2)
====
