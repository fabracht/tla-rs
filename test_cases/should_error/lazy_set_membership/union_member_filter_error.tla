---- MODULE union_member_filter_error ----
EXTENDS Naturals, FiniteSets
VARIABLE x
Init == x = 1
Next == UNCHANGED x
Inv == {x} \in UNION {{s \in SUBSET {1, 2} : 1 \div (Cardinality(s) - 2) < 5}, {{3}}}
====
