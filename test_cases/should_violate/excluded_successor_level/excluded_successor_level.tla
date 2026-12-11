---- MODULE excluded_successor_level ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1
AC == x' <= 2
Inv == TLCGet("level") <= 3
====
