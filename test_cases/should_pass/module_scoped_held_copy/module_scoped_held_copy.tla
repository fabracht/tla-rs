---- MODULE module_scoped_held_copy ----
EXTENDS Naturals
VARIABLES a, b, c, d
Def == 10..11
I == INSTANCE MSHA
K == INSTANCE MSHB WITH Kb <- 1
Init == a \in I!UseA /\ b \in I!UseB /\ c \in I!UseC /\ d \in K!Op
Next == UNCHANGED <<a, b, c, d>>
====
