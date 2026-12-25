---- MODULE InfixPrimed ----
EXTENDS Integers
VARIABLE x
a ## b == x + a + b
a \oplus b == a ## (b ## 0)
G(F(_, _), a) == F(a, 1)
Init == x = 0
Next == x' = (x + 1) % 3
P == [][/\ (1 ## 2)' = x' + 3
        /\ (1 \oplus 2)' = x' + x' + 3
        /\ G(##, 2)' = x' + 3
        /\ (LET f(z) == z ## 1 IN f(2))' = x' + 3
        /\ [i \in 0..2 |-> i ## 1]'[2] = x' + 3]_x
====
