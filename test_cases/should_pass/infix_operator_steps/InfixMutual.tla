---- MODULE InfixMutual ----
EXTENDS Integers
VARIABLE x
RECURSIVE F(_)
a ** b == IF a = 0 THEN x' = b ELSE F(a - 1)
a ## b == IF a = 0 THEN a ** b ELSE F(a - 1)
F(n) == IF n = 0 THEN 0 ** ((x + 1) % 3) ELSE n ## 1
Init == x = 0
Next == 2 ## 1 \/ 1 ** 2
====
