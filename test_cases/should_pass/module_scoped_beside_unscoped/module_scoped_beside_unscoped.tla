---- MODULE module_scoped_beside_unscoped ----
EXTENDS MSUPaxos
VARIABLES x, y, z
PaxosBallot == 0..1
VotingBallot == 5..7
Init == x \in Ballot /\ y \in V!VotingBallots /\ z \in V!Ballot
Next == UNCHANGED <<x, y, z>>
====
