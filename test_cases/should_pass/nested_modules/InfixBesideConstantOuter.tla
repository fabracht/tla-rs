---- MODULE InfixBesideConstantOuter ----
EXTENDS Naturals
a \oplus b == a * 10 + b
---- MODULE N ----
EXTENDS Naturals
CONSTANT oplus
V == oplus + (1 \oplus 2)
====
I == INSTANCE N WITH oplus <- 700
====
