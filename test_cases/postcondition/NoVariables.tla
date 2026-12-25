---- MODULE NoVariables ----
EXTENDS Integers, TLC
ASSUME TLCSet(1, 2)
Post == TLCGet(1) = 3
====
