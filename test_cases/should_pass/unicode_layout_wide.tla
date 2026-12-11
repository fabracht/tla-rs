---- MODULE unicode_layout_wide ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == (*😀*) /\ x' = 1 \/ x' = 2
               /\ x' = 2 \/ x' = 3
====
