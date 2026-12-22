---- MODULE FilterOverOperatorInNext ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES a
Ab(S) == S \cup {0}
Big == {v \in Ab(Nat) : v > 5}
Init == a = 99
Next == a' = a + 1 /\ a < 103 /\ a \in Big
T == a < 102
====
