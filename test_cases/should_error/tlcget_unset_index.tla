---- MODULE tlcget_unset_index ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == UNCHANGED x
InvGet == TLCGet(42) = FALSE
====
