---- MODULE InfixLetNested ----
EXTENDS Integers
VARIABLE x
a ## b == a + b + x
Init == x = 0
Next == /\ x' \in 0..3
        /\ (LET a && b == a + b + x IN (1 && 2) ## 0 <= 7)'
        /\ (LET a && b == a + b + x IN LET e $$ f == e ## f IN 1 && 2 <= 5)'
Step == [][(LET a && b == a + b + x IN (1 && 2) ## 0)' = 3 + 2 * x']_x
Reach == x < 2 => ENABLED (x' = x + 1 /\ (LET c && d == c + d + x IN LET e $$ f == e ## f IN 1 && 2)' = 4 + x)
====
