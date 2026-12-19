---- MODULE axiom_not_evaluated ----
EXTENDS AxBase
AXIOM RootAx == N > 7
AXIOM N > 8
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
====
