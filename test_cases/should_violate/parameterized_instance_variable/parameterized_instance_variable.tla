---- MODULE parameterized_instance_variable ----
EXTENDS Naturals
VARIABLES a, b
P(v) == INSTANCE PV WITH x <- v
Init == a = 0 /\ b = 0
Next == \/ P(a)!Step /\ UNCHANGED b
        \/ P(b)!Step /\ UNCHANGED a
Inv == ~(a = 2 /\ b = 1)
====
