---- MODULE AssumptionError ----
EXTENDS Naturals
CONSTANT N
ASSUME N \div 0 > 5
VARIABLE x
Init == x = 0
Next == UNCHANGED x
====
