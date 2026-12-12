---- MODULE symbol_infix_invariant ----
EXTENDS Naturals
VARIABLE x
a ** b == a * b
a ++ b == 10 * a + b * b
Init == x = 0
Next == x < 3 /\ x' = x + 1
InvBounded == x ** x ++ 1 < 5
====
