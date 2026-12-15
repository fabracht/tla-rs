---- MODULE unchanged_let_of_variable ----
EXTENDS Naturals
VARIABLES x, y, f
Init == x = 0 /\ y = 0 /\ f = <<0, 0>>
Next == x < 2 /\ x' = x + 1 /\ UNCHANGED (LET z == y IN z) /\ f' = f
====
