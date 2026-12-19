---- MODULE constant_module_cfg_directives ----
EXTENDS Naturals, TLC
CONSTANT S
Holds == 1 = 1
Sym == Permutations(S)
ASSUME S # {}
====
