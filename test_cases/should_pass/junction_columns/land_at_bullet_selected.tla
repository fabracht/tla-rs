---- MODULE land_at_bullet_selected ----
VARIABLES a, b, c, d, e
vars == <<a, b, c, d, e>>
P ==
  /\ a
  /\ b
  \land c
R == P!2
Init == /\ a \in BOOLEAN /\ b \in BOOLEAN /\ c \in BOOLEAN /\ d \in BOOLEAN /\ e \in BOOLEAN
        /\ ~b /\ R
Next == UNCHANGED vars
====
