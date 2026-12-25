---- MODULE InfixInLet ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == LET a \bullet b == a' = b
            a ## b == a + b + x
        IN  x \bullet ((x + 1) % 3) /\ (1 ## 1)' = 2 + x'
Inv == ENABLED (LET a \bullet b == a' = b IN x \bullet 7)
====
