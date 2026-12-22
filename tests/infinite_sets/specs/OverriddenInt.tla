---- MODULE OverriddenInt ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES a
NatO == -2..2
Init == a \in Int
Next == a' \in {n \in Int : n # a}
TypeOK == a \in Int /\ Int = -2..2 /\ Int \ {0} = {-2,-1,1,2} /\ SUBSET Int # {} /\ [s: {n \in Int : n > 0}] = {[s|->1],[s|->2]}
Live == \A n \in Int : [](a \in Int)
====
