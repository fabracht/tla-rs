---- MODULE standard_modules_extended ----
EXTENDS Naturals, Randomization, Json, Toolbox
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == x >= 0
====
