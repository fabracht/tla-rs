---- MODULE if_branch_or_operand_list_then_and ----
VARIABLES a, b, c, d, e
vars == <<a, b, c, d, e>>
P == IF a THEN \/ b
               \/ c
              \/ /\ d
                 /\ e
              /\ TRUE
          ELSE TRUE
Init == /\ a \in BOOLEAN /\ b \in BOOLEAN /\ c \in BOOLEAN /\ d \in BOOLEAN /\ e \in BOOLEAN
        /\ P
Next == UNCHANGED vars
====
