---- MODULE if_branch_and_then_or ----
VARIABLES a, b, c, d, e
vars == <<a, b, c, d, e>>
P == IF a THEN /\ b
               /\ c
              /\ d
              \/ e
          ELSE TRUE
Init == /\ a \in BOOLEAN /\ b \in BOOLEAN /\ c \in BOOLEAN /\ d \in BOOLEAN /\ e \in BOOLEAN
        /\ P
Next == UNCHANGED vars
====
