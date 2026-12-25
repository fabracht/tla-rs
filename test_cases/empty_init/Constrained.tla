---- MODULE Constrained ----
EXTENDS Integers, TLC
CONSTANT N
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
False == N > 5
True == N < 5
AtStart == TLCGet("level") < 1
Number == N
Reading == x > 5
====
