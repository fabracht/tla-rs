---- MODULE static_instance_operator ----
EXTENDS Naturals
VARIABLES x, y
I == INSTANCE MS
Act(w) == I!Inc(w) /\ UNCHANGED y
Next == Act(x)
Inv == x <= 3 /\ y <= 3
Init == x = 0 /\ y = 0
====
