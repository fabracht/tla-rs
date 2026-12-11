---- MODULE scenario_assume_false ----
EXTENDS Integers, TLC
ASSUME FALSE
VARIABLE x
Init == x = 0
Next == x' = x + 1
====
