---- MODULE quantifier_body_in_parens ----
VARIABLES a, b, c, d, e
vars == <<a, b, c, d, e>>
P ==
  ( /\ \E q \in {a, b} : q
         \/ c
    /\ d )
Init == /\ a \in BOOLEAN /\ b \in BOOLEAN /\ c \in BOOLEAN /\ d \in BOOLEAN /\ e \in BOOLEAN
        /\ P
Next == UNCHANGED vars
====
