---- MODULE list_continued_else_branch ----
VARIABLES a, b, c, d, e
vars == <<a, b, c, d, e>>
P ==
  /\ IF a THEN b
          ELSE /\ c
               /\ d
     /\ e
Init == /\ a \in BOOLEAN /\ b \in BOOLEAN /\ c \in BOOLEAN /\ d \in BOOLEAN /\ e \in BOOLEAN
        /\ P
Next == UNCHANGED vars
====
