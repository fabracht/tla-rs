---- MODULE extended_false_assume ----
EXTENDS Naturals, ExtAssume
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
