---- MODULE extended_false_assumption ----
EXTENDS EFABase
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
====
