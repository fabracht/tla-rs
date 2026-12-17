---- MODULE union_member_error ----
EXTENDS Naturals
VARIABLE x
Init == x = 1
Next == UNCHANGED x
Inv == x \in UNION {{1}, {<<1>>[5]}}
====
