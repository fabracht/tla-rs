---- MODULE filter_predicate_error ----
EXTENDS Naturals
VARIABLE x
Init == x = 1
Next == UNCHANGED x
Inv == x \in {y \in {0, 1} : 10 \div y > 0}
====
