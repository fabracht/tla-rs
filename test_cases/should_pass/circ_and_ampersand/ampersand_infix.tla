---- MODULE ampersand_infix ----
EXTENDS Integers
VARIABLE x
F(_ & _, a, b) == a & b
Mul(a, b) == a * b
a & b == a - b
a && b == a - b
a | b == a - b
Init == x = 10 & 3 & 2
Next == x < 7 /\ x' = x + (2 & 1)
Inv == /\ 2 & 1 + 1 = 2
       /\ 2 ^ 2 & 1 = 3
       /\ 10 && 3 && 2 = 5
       /\ 2 && 1 + 1 = 2
       /\ 10 | 3 | 2 = 5
       /\ 2 | 1 * 3 = -1
       /\ &(7, 2) = 5
       /\ |(7, 2) = 5
       /\ &(7, 2) * 2 = 10
       /\ F(&, 5, 2) = 3
       /\ F(Mul, 2, 3) = 6
====
