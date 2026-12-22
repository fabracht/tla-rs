---- MODULE implies_right_of_bullet_in_parens ----
VARIABLES a, b, c, d, e
vars == <<a, b, c, d, e>>
P ==
  ( /\ a
    /\ b
       => c )
Init == /\ a \in BOOLEAN /\ b \in BOOLEAN /\ c \in BOOLEAN /\ d \in BOOLEAN /\ e \in BOOLEAN
        /\ P
Next == UNCHANGED vars
====
