---- MODULE junction_lists ----
EXTENDS Naturals
VARIABLE x
a == x % 2 = 1
b == (x \div 2) % 2 = 1
c == (x \div 4) % 2 = 1
d == (x \div 8) % 2 = 1
P == /\ \/ a
        \/ b
     /\ c \/ d
     /\ x # 15 => (a /\ b) \/ (c => d)
Q == \/ /\ a
        /\ b
     \/ c /\ d
R == a \/ /\ b
          /\ c
        \/ d
Init == x \in 0..15 /\ (P \/ Q \/ R)
Next == UNCHANGED x
====
