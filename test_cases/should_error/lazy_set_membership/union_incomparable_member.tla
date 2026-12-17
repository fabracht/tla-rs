---- MODULE union_incomparable_member ----
EXTENDS Naturals
VARIABLE x
Init == x = 1
Next == UNCHANGED x
Inv == x \notin UNION {{"a", "b"}, {}}
====
