---- MODULE mod_nonpositive_divisor ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == UNCHANGED x
InvMod == 7 % (-2) = -1
====
