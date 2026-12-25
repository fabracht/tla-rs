---- MODULE InfixBesideConstantExtends ----
EXTENDS Naturals, InfixBesideConstantOperator
---- MODULE N ----
EXTENDS Naturals
CONSTANT oplus
V == oplus + (1 \oplus 2)
====
I == INSTANCE N WITH oplus <- 700
====
