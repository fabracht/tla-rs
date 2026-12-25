---- MODULE StepLetParameter ----
EXTENDS StepOperators
Through(p, n) == LET F(k) == p + k IN Set(F(1), n)
====
