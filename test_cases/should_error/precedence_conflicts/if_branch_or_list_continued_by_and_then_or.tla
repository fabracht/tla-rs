---- MODULE if_branch_or_list_continued_by_and_then_or ----
EXTENDS Naturals
VARIABLE x
a == x % 2 = 1
b == (x \div 2) % 2 = 1
c == (x \div 4) % 2 = 1
P == IF x > 3 THEN \/ a
                   \/ b
                 /\ c
                 \/ x = 0
              ELSE FALSE
Init == x \in 0..15 /\ P
Next == UNCHANGED x
====
