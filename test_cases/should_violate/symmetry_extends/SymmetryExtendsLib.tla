---- MODULE SymmetryExtendsLib ----
EXTENDS TLC
CONSTANT a, b, c
Pick(S, T) == Permutations(S)
Sym == Pick({a, b}, {c})
====
