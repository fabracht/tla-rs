---- MODULE module_scoped_instance_copy ----
EXTENDS Naturals
VARIABLES x, y
I == INSTANCE MSCMod
B == INSTANCE MSCBase WITH Lo <- 10
MCBallot == 5..7
Init == x \in I!UsesMod /\ y \in B!Ballot
Next == UNCHANGED <<x, y>>
====
