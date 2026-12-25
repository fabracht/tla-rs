---- MODULE InfixPrimedUnassigned ----
EXTENDS Naturals
VARIABLES x, r
a ** b == a + b + r
Init == x = 0 /\ r = 0
Next == x' = (x + 1) % 3 /\ r' = r
Inv == ENABLED ((0 ** 0)' = r + 1 /\ x' = x)
====
