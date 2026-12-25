---- MODULE StepOperators ----
EXTENDS Integers
Set(a, b) == a' = b
Differ(a, b) == Set(a, b) \/ a' = b + 1
====
