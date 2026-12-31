---- MODULE cliff_init ----
EXTENDS Naturals
VARIABLES f, y
Guard == \A i \in 1..22 : (i > 0 \/ i < 100)
Init == /\ Guard
        /\ f \in [1..22 -> {0}]
        /\ \A i \in 1..22 : (f[i] = 0 \/ f[i] < 5)
        /\ y \in 0..1
Next == UNCHANGED <<f, y>>
Inv == TRUE
====
