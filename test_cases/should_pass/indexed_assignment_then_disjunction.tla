---- MODULE indexed_assignment_then_disjunction ----
EXTENDS Integers
VARIABLE f
Init == f = <<0, 0>>
Next == f[1] = 0 /\ f'[1] = 1 /\ (f'[2] = 1 \/ f'[2] = 2)
====
