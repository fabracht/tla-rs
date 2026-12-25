---- MODULE Levels ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x < 3 /\ x' = x + 1
Bound == TLCGet("level") < 3
Shown == <<x, PrintT(<<"level", TLCGet("level"), x>>)>>
Always == TRUE
Time == JavaTime > 1700000000 /\ JavaTime < 2147483647 /\ JavaTime \in Nat
====
