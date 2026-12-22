---- MODULE land_at_bullet_then_implies ----
VARIABLES a, b, c, d, e
vars == <<a, b, c, d, e>>
P ==
  /\ a
  \land b => c
Init == /\ a \in BOOLEAN /\ b \in BOOLEAN /\ c \in BOOLEAN /\ d \in BOOLEAN /\ e \in BOOLEAN
        /\ P
Next == UNCHANGED vars
====
