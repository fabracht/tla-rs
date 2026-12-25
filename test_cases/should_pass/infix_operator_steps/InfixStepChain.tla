---- MODULE InfixStepChain ----
EXTENDS Integers
VARIABLE x
a ** b == a' = b
Set1(p, n) == p ** n
a ++ b == Set1(a, b)
Set2(p, n) == p ++ n
a ## b == Set2(a, b)
Set3(p, n) == p ## n
Init == x = 0
Next == x' \in 0..3 /\ ~Set3(x, 1)
====
