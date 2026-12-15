---- MODULE unchanged_primed_index ----
EXTENDS Naturals
VARIABLES x, f
Init == x = 0 /\ f = <<0, 0>>
Next == x < 2 /\ x' = x + 1 /\ UNCHANGED f[x']
====
