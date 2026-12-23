---- MODULE if_condition_in_parens ----
VARIABLES a, b, c, d, e
vars == <<a, b, c, d, e>>
P ==
  ( IF /\ a
       /\ \/ b
          \/ c
       /\ d
    THEN e ELSE a )
Init == /\ a \in BOOLEAN /\ b \in BOOLEAN /\ c \in BOOLEAN /\ d \in BOOLEAN /\ e \in BOOLEAN
        /\ P
Next == UNCHANGED vars
====
