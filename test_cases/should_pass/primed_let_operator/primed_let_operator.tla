---- MODULE primed_let_operator ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1 /\ (LET f(a) == a + x IN f(0))' = 1
====
