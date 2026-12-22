---- MODULE in_left_of_or_list ----
VARIABLES a, b, c, d, e
vars == <<a, b, c, d, e>>
P ==
  \/ a
  \/ b
 \in {FALSE}
Init == /\ a \in BOOLEAN /\ b \in BOOLEAN /\ c \in BOOLEAN /\ d \in BOOLEAN /\ e \in BOOLEAN
        /\ P
Next == UNCHANGED vars
====
