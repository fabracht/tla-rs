---- MODULE InfixInit ----
EXTENDS Integers
VARIABLE x
a ** b == a \in {b, b + 1}
Init == x ** 1
Next == x' = x
====
