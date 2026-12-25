---- MODULE StepLetOperators ----
EXTENDS StepOperators
Named(p) == LET Is(c) == Set(c, 2) IN Is(p + 1)
Infix(p) == LET a ## b == a' = b IN p ## 2
====
