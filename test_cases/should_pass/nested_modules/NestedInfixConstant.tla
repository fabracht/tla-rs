---- MODULE NestedInfixConstant ----
EXTENDS Naturals
VARIABLE x
  ---- MODULE Combined ----
  CONSTANTS a, _\oplus_
  Total == a \oplus 2
  ====
INSTANCE NestedInfixConstantLater
Sum == INSTANCE Combined WITH a <- 1, \oplus <- +
Init == x = 0
Next == UNCHANGED x
Inv == Sum!Total = 3 /\ (1 \oplus 2) = 7
====
