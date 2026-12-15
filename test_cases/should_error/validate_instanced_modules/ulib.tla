---- MODULE ulib ----
EXTENDS Integers
VARIABLE x
Unused == x +++ ))
Init == x = 0
Next == x' = (x + 1) % 4
====
