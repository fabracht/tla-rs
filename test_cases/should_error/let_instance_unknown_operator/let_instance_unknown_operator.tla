---- MODULE let_instance_unknown_operator ----
VARIABLE y
Init == y = 0
Next == UNCHANGED y
Inv == LET M == INSTANCE LetUnknownInner WITH c <- 1 IN M!Nope = 1
====
