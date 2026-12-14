---- MODULE times_negative ----
EXTENDS Integers
VARIABLE x
V == 3 * -2
Init == x = V
Next == UNCHANGED x
====
