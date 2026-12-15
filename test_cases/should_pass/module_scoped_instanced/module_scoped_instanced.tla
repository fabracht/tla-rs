---- MODULE module_scoped_instanced ----
EXTENDS Naturals
VARIABLES x, y, z
B == INSTANCE MSIBase
Ballot == 0..1
MCBallot == 5..7
Init == x \in B!Ballot /\ y \in B!Uses /\ z \in Ballot
Next == UNCHANGED <<x, y, z>>
====
