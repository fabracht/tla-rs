---- MODULE times_then_div ----
EXTENDS Integers
VARIABLE x
V == 6 * 4 \div 3
Init == x = V
Next == UNCHANGED x
====
