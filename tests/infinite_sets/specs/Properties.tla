---- MODULE Properties ----
EXTENDS Integers, Sequences, FiniteSets, TLC
VARIABLES a
Init == a = 1000
Next == a' = a
Ab(S) == S \cup {0}
Ok == [](a \in {v \in Ab(Nat) : v > 5})
Lv == <>(a \in {v \in Ab(Nat) : v > 5})
====
