---- MODULE tlcset_string_index ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\ TLCSet("a", 7)
Next == UNCHANGED x
====
