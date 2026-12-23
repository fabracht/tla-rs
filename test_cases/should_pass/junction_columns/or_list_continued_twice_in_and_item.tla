---- MODULE or_list_continued_twice_in_and_item ----
VARIABLES a, b, c, d, e
vars == <<a, b, c, d, e>>
P ==
  /\ \/ a
     \/ b
   \/ c \/ d
  /\ e
Init == /\ a \in BOOLEAN /\ b \in BOOLEAN /\ c \in BOOLEAN /\ d \in BOOLEAN /\ e \in BOOLEAN
        /\ P
Next == UNCHANGED vars
====
