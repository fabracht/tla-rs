---- MODULE list_continued_if_branch_and ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == IF x < 3
        THEN /\ x' = x + 1
             /\ y' = y
         /\ x < 2
        ELSE UNCHANGED <<x, y>>
Inv == x < 3
====
