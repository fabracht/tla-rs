---- MODULE closing_paren_left_of_list ----
VARIABLES a, b, c, d, e
vars == <<a, b, c, d, e>>
P ==
    ( /\ a
      /\ b
  )
Init == /\ a \in BOOLEAN /\ b \in BOOLEAN /\ c \in BOOLEAN /\ d \in BOOLEAN /\ e \in BOOLEAN
        /\ P
Next == UNCHANGED vars
====
