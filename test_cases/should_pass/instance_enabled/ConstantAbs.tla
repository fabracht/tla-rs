---- MODULE ConstantAbs ----
EXTENDS Naturals
VARIABLES q, r
CONSTANT prec
a \prec b == a < b
En == ENABLED (r' = r + 1 /\ prec = 5 /\ 1 \prec 2) /\ 2 \prec 3
====
