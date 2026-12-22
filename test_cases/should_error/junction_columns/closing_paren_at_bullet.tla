---- MODULE closing_paren_at_bullet ----
VARIABLES a, b, c, d, e
vars == <<a, b, c, d, e>>
P ==
  /\ (a
  )
  /\ b
Init == /\ a \in BOOLEAN /\ b \in BOOLEAN /\ c \in BOOLEAN /\ d \in BOOLEAN /\ e \in BOOLEAN
        /\ P
Next == UNCHANGED vars
====
