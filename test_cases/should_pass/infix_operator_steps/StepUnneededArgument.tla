---- MODULE StepUnneededArgument ----
EXTENDS Integers
VARIABLE x

RECURSIVE Below(_)
Below(n) == IF n = 0 THEN 1 ELSE Below(n - 1)

p ## q == IF q > 0 /\ q' > 0
          THEN p + p' + p + p' + p + p' + p + p' + p + p'
          ELSE 0

Init == x = 0
Next == x < 3 /\ x' = x + 1
Kept == [][(Below(x - 1) ## x) >= 0]_x
====
