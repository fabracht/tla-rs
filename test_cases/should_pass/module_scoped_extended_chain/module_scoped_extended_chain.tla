---- MODULE module_scoped_extended_chain ----
EXTENDS Naturals
VARIABLES x, y
I == INSTANCE MSEMid
B == INSTANCE MSEBase
MCBallot == 5..7
Init == x \in I!UsesMid /\ y \in B!Ballot
Next == UNCHANGED <<x, y>>
====
