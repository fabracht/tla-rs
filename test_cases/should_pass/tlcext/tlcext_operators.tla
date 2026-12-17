---- MODULE tlcext_operators ----
EXTENDS Naturals, TLCExt
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == /\ AssertEq(TLCNoOp(x), x)
       /\ TLCCache(x + 1, {}) = x + 1
====
