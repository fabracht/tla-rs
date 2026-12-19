---- MODULE union_then_minus ----
VARIABLE x
S == UNION {{1}} \ {1}
Init == x \in S
Next == UNCHANGED x
====
