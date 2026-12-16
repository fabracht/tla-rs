---- MODULE NBEInst ----
EXTENDS Integers, TLC
W(a) == a > -1 \/ TLCSet(2, a)
====
