---- MODULE lazy_unused_argument ----
EXTENDS Integers
VARIABLE x
Second(a, b) == b
Ite(c, t, e) == IF c THEN t ELSE e
a (+) b == b
Init == x \in {0, 1, 2}
Next == x' = Ite(x > 1, 7 \div (x - 1), x)
InvArgument == Second(7 \div 0, TRUE)
InvInfix == (7 \div 0) (+) TRUE
InvLet == LET m == 7 \div (x - 1) IN x > 1 => m > 0
====
