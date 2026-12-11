---- MODULE list_continued_nested_and_list ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == /\ x < 3
        /\ /\ x' = x + 1
           /\ TRUE
         /\ x' # 2
====
