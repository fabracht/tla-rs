---- MODULE tlcext_assert_eq ----
EXTENDS Naturals, TLCExt
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
Inv == AssertEq(x, x % 2)
====
