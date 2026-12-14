---- MODULE exists_body_or_list_continued_by_and_then_or ----
EXTENDS Naturals
VARIABLE x
a == x % 2 = 1
b == (x \div 2) % 2 = 1
c == (x \div 4) % 2 = 1
P == \E y \in {0} : \/ a
                    \/ b
                  /\ c
                  \/ x = y
Init == x \in 0..15 /\ P
Next == UNCHANGED x
====
