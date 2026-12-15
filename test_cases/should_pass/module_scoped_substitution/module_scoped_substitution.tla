---- MODULE module_scoped_substitution ----
EXTENDS MSSBase
VARIABLE x
MCBallot == 0..2
Init == x \in Ballot
Next == UNCHANGED x
====
