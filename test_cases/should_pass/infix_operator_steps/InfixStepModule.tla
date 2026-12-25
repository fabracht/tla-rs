---- MODULE InfixStepModule ----
EXTENDS Integers
CONSTANT c
VARIABLE x
a ## b == x + a + b + c
a ** b == a' = b + c - 1
Step == x ** ((x + 1) % 3)
Primed == (1 ## 2)'
====
