---- MODULE list_continued_if_branch_in_and_item ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == /\ x < 3
        /\ IF x = 0 THEN /\ x' = 1
                         /\ TRUE
                     /\ x' # 5
                    ELSE x' = x + 1
====
