---- MODULE tlcset_negative_index ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(-1, 3)
Next == UNCHANGED x
Inv == TLCGet(-1) = 3
====
