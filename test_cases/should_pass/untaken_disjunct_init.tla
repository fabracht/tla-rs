---- MODULE untaken_disjunct_init ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\ (x = 0 \/ TLCSet(-1,1))
Next == x < 2 /\ x' = x + 1
Inv == TRUE
====
