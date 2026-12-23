---- MODULE NextGuards ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x
B == {n \in Nat : n > 5}
Init == x = 1000
Next == \/ x \in B \cup {0} /\ x' = 2000
        \/ x \notin B \cup {0} /\ x' = 3000
        \/ x' \in B \cap {x, 4000}
T == x \in {1000,2000,4000}
====
