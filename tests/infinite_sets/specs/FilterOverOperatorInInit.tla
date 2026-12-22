---- MODULE FilterOverOperatorInInit ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES a
Ab(S) == S \cup {0}
Big == {v \in Ab(Nat) : v > 5}
Init == a = 1000 /\ a \in Big
Next == a' = a + 1 /\ a < 1003 /\ a \in Big
====
