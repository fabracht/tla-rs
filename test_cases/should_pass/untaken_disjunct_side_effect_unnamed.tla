---- MODULE untaken_disjunct_side_effect_unnamed ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 0)
Next == (x < 2 /\ x' = x + 1 /\ (x' > 0 \/ TLCSet(1, 5))) \/ (x = 9 /\ x' = x)
Inv == TLCGet(1) = 0
====
