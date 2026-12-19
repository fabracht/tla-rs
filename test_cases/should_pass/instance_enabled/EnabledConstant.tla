---- MODULE EnabledConstant ----
EXTENDS Naturals
CONSTANT K
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
I == INSTANCE ConstAbs WITH y <- K
Inv == I!En
====
