---- MODULE prime_read_before_assigned ----
EXTENDS Naturals, Sequences
VARIABLES x, f
Init == x = 0 /\ f = <<0, 0>>
Next == x < 2 /\ x' = x + 1 /\ f'[1] = f[1] /\ f' = f
Inv == f = <<0, 0>>
====
