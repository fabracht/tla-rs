---- MODULE PrimedMembership ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x
Init == x = 1000
In(S) == x' \in S
Next == x' = x - 1 /\ x > 995 /\ In({n \in Nat : n > 5} \cup {0}) /\ LET Q == {m \in Nat : m > 5} IN x' \in Q
====
