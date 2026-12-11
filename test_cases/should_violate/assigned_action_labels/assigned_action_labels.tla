---- MODULE assigned_action_labels ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Up == x' > x
Down == x' < x
Next == \/ x' = (x + 1) % 3 /\ x = 5
        \/ (x' = (x + 1) % 3 /\ (Up \/ Down))
Inv == x /= 2
====
