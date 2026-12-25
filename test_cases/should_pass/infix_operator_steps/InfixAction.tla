---- MODULE InfixAction ----
EXTENDS Integers
VARIABLES x, y
a ** b == a' = b
a ## b == IF a > b THEN x' = 0 ELSE x' = a + 1
a && b == a /\ b
Init == x = 0 /\ y = 0
Next == (x ## 1) && (y ** x)
Inv == ENABLED (x ** 7) /\ ~ ENABLED ((x ** 1) && (x ** 2))
P == [][y' = x]_<<x, y>>
====
