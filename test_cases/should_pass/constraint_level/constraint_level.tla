---- MODULE constraint_level ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1
AC == TLCGet("level") < 3
====
