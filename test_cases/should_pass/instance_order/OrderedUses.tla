---- MODULE OrderedUses ----
EXTENDS Naturals, OrderExtended
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Early == Eleven
Bound(Ten) == Ten
INSTANCE OrderLibrary
Between == Ten
INSTANCE OrderAgain
Inv ==
  /\ Early = 11
  /\ Bound(1) = 1
  /\ Between = 10
  /\ F(1) = 2
  /\ 1 ++ 1 = 2
  /\ K!One = 1
  /\ Twelve = 12
====
