---- MODULE constant_module_ignored_constraints ----
EXTENDS Naturals
Num == 7
Err == (CHOOSE n \in 1..3 : n > 5) = 1
ASSUME TRUE
====
