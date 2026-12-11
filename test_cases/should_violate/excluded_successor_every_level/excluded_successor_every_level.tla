---- MODULE excluded_successor_every_level ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == (x < 3 /\ x' = x + 1) \/ (x \in {0, 2} /\ x' = 99)
AC == x' /= 99
Inv == x = 99 => TLCGet("level") < 3
====
