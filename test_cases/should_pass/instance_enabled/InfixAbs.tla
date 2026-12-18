---- MODULE InfixAbs ----
EXTENDS Naturals
VARIABLES q, r
n ++ m == q' + n + m
En == ENABLED (q' = 5 /\ r' = 0 ++ 0)
====
