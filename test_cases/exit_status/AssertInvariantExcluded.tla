---- MODULE AssertInvariantExcluded ----
EXTENDS Naturals, TLC
VARIABLE x
Init == x = 0
Next == x' = x + 1
Constr == x < 2
Inv == Assert(x < 2, "inv")
====
