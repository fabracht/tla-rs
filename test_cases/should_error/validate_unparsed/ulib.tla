---- MODULE ulib ----
EXTENDS Integers

VARIABLE x

Unused == x +++ ))

TypeOK == x \in 0..3

Init == x = 0

Next == x' = (x + 1) % 4
====
