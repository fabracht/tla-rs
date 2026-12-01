---- MODULE tlcget_negative ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x' = x
Inv == TLCGet(-1) = FALSE
====
