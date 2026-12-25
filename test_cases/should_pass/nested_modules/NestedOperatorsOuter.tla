---- MODULE NestedOperatorsOuter ----
EXTENDS Naturals
a ## b == a * 10 + b
  ---- MODULE Inner ----
  G == 1 ## 2
  ====
T(k) == INSTANCE Inner
U == INSTANCE Inner
====
