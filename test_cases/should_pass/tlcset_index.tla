---- MODULE tlcset_index ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(42, 1)
Next == UNCHANGED x
InvGet == TLCGet(42) = 1
====
