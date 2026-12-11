---- MODULE lazy_used_argument ----
EXTENDS Integers
VARIABLE x
Second(a, b) == b
Init == x = 0
Next == UNCHANGED x
InvArgument == Second(TRUE, 7 \div 0 = 1)
====
