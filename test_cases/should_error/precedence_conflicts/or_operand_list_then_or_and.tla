---- MODULE or_operand_list_then_or_and ----
EXTENDS Naturals
VARIABLE x
a == x % 2 = 1
b == (x \div 2) % 2 = 1
c == (x \div 4) % 2 = 1
d == (x \div 8) % 2 = 1
e == x > 5
P == a \/ /\ b
          /\ c
        \/ d
        /\ e
Init == x \in 0..15 /\ P
Next == UNCHANGED x
====
