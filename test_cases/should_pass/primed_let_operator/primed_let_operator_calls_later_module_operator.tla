---- MODULE primed_let_operator_calls_later_module_operator ----
EXTENDS Naturals
VARIABLES x, y
Top(c) == LET H(b) == b + 10 IN H(c)
RECURSIVE H(_)
Init == x = 0 /\ y = 10
Next == x < 3 /\ x' = x + 1 /\ y' = (LET f(a) == H(a) IN LET z == f(0) IN Top(z))'
H(n) == IF n = 0 THEN x ELSE H(n-1)
Inv == y = x + 10
====
