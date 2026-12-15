---- MODULE module_scoped_held_copy_value ----
EXTENDS Naturals
VARIABLES y, z
K == INSTANCE MSHB WITH Kb <- 1
Init == y \in K!Op /\ z \in K!UseC
Next == UNCHANGED <<y, z>>
====
