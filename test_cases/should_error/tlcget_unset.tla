---- MODULE tlcget_unset ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = x
Inv == TLCGet(42) = FALSE
====
