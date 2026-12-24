---- MODULE InfixAndConstantInner ----
EXTENDS Naturals
CONSTANT oplus
a \oplus b == a * 10 + b
S == INSTANCE InfixAndConstantLeaf WITH c <- 1 \oplus 2
====
