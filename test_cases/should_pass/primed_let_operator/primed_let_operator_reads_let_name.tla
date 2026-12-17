---- MODULE primed_let_operator_reads_let_name ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 4 /\ x' = x + 1 /\ (LET z == x IN LET f(a) == a + z IN f(0) < 3)'
====
