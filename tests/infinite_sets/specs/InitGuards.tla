---- MODULE InitGuards ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES x,y
B == {n \in Nat : n > 5}
Init == x = 1000 /\ x \in B \cup {0} /\ y \in {n \in 0..1001 : n \in B \cup {0} /\ n > 998}
Next == x' = x /\ y' \in (B \cap {y, 2000}) 
====
