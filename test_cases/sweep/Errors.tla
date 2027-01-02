---- MODULE Errors ----
EXTENDS Integers, TLC
CONSTANT N
ASSUME N > 0
VARIABLE x
Init == x = 1 /\ Assert(N # 1, "bad Init")
Next == x < 2 /\ x' = x + 1 /\ Assert(N # 2, "bad Next")
Low == x < 2
Seen == Assert(N # 3, "bad invariant")
====
