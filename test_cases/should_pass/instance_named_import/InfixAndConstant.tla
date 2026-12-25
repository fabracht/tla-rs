---- MODULE InfixAndConstant ----
VARIABLE x
Init == x = 0
Next == x' = x
M == INSTANCE InfixAndConstantMiddle
Inv == M!N!S!V = 12
====
