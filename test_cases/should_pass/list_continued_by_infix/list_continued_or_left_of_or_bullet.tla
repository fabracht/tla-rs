---- MODULE list_continued_or_left_of_or_bullet ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == \/ /\ x' \in {1, 2}
         /\ x' \in {2, 3}
         /\ x' # 3
   \/ x' = 9
====
