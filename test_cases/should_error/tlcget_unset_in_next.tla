---- MODULE tlcget_unset_in_next ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = TLCGet(42)
====
