---- MODULE SymmetryOverrideLib ----
EXTENDS TLC
CONSTANT a, b, c
Pick(S, T) == Permutations(S)
Other == Pick({a, b}, {c})
====
