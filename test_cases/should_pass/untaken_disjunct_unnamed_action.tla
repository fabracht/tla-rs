---- MODULE untaken_disjunct_unnamed_action ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == (x < 2 /\ x' = x + 1 /\ (x' > 0 \/ TLCSet(-1, 1))) \/ (x = 9 /\ x' = x)
====
