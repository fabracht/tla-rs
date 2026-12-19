---- MODULE constant_module_failing_invariant ----
EXTENDS Naturals
Err == (CHOOSE n \in 1..3 : n > 5) = 1
ASSUME TRUE
====
