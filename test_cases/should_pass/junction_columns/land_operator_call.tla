---- MODULE land_operator_call ----
VARIABLES a, b, c, d, e
vars == <<a, b, c, d, e>>
P ==
  /\ \land(a, b)
  /\ c
Init == /\ a \in BOOLEAN /\ b \in BOOLEAN /\ c \in BOOLEAN /\ d \in BOOLEAN /\ e \in BOOLEAN
        /\ P
Next == UNCHANGED vars
====
