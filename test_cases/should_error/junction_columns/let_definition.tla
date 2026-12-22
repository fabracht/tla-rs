---- MODULE let_definition ----
VARIABLES a, b, c, d, e
vars == <<a, b, c, d, e>>
P ==
  /\ LET
  q == a IN q
  /\ b
Init == /\ a \in BOOLEAN /\ b \in BOOLEAN /\ c \in BOOLEAN /\ d \in BOOLEAN /\ e \in BOOLEAN
        /\ P
Next == UNCHANGED vars
====
