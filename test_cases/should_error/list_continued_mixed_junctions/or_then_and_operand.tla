---- MODULE or_then_and_operand ----
VARIABLES a, b, c, d
vars == <<a, b, c, d>>
P ==
  \/ a
  \/ b
 \/ c
    /\ d
Init == /\ a \in BOOLEAN /\ b \in BOOLEAN /\ c \in BOOLEAN /\ d \in BOOLEAN
        /\ P
Next == UNCHANGED vars
====
