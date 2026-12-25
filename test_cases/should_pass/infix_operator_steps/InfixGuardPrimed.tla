---- MODULE InfixGuardPrimed ----
EXTENDS Integers
VARIABLE x
a \prec b == a < b + x
Init == x = 0
Next == x' \in 0..3 /\ (1 \prec 1)'
====
