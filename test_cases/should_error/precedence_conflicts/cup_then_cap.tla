---- MODULE cup_then_cap ----
VARIABLE x
S == {1} \cup {2} \cap {2}
Init == x \in S
Next == UNCHANGED x
====
