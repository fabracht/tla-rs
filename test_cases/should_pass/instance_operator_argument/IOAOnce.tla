---- MODULE IOAOnce ----
EXTENDS Naturals, TLC
CONSTANT Lim
Bump == IF TLCSet(1, TLCGet(1) + 1) THEN Lim ELSE 0
Thrice(a) == a + a + a
====
