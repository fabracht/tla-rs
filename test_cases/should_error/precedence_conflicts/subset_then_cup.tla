---- MODULE subset_then_cup ----
VARIABLE x
S == SUBSET {1} \cup {{2}}
Init == x \in S
Next == UNCHANGED x
====
