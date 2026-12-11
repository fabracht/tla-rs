---- MODULE lazy_deferred_chain ----
EXTENDS Naturals
VARIABLE x
RECURSIVE Rec(_, _)
Rec(n, a) == IF n = 0 THEN 0 ELSE Rec(n - 1, a + 1)
Init == x = 0
Next == UNCHANGED x
Inv == Rec(1000, 1 \div x) = 0
====
