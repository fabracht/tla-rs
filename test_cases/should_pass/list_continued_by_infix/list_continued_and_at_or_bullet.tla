---- MODULE list_continued_and_at_or_bullet ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == /\ x < 3
        /\ \/ /\ x' = x + 1
              /\ TRUE
           /\ x' # 2
====
