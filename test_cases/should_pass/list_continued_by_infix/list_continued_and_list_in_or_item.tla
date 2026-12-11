---- MODULE list_continued_and_list_in_or_item ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ /\ x' \in {1, 2}
         /\ x' \in {2, 3}
====
