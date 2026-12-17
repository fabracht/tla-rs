---- MODULE tlcext_assume ----
EXTENDS Naturals, TLCExt
ASSUME AssertEq(1 + 1, TLCNoOp(2))
====
