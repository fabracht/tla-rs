---- MODULE bullet_in_braces ----
VARIABLES a, b, c, d, e
vars == <<a, b, c, d, e>>
P ==
  /\ {q \in {a} :
 /\ q} = {}
  /\ b
Init == /\ a \in BOOLEAN /\ b \in BOOLEAN /\ c \in BOOLEAN /\ d \in BOOLEAN /\ e \in BOOLEAN
        /\ P
Next == UNCHANGED vars
====
