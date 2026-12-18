---- MODULE EnabledConstantNamedLikeOperator ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
I == INSTANCE ConstantAbs WITH q <- x, r <- 0, prec <- 5
Inv == I!En
====
