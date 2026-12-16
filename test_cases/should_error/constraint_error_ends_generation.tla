---- MODULE constraint_error_ends_generation ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0 /\ TLCSet(1, 0)
Next == x = 0 /\ x' \in {1, 2, 3}
Inv == TLCGet("level") >= 0
Constr == TLCSet(1, TLCGet(1) + 1) /\ (TLCGet(1) = 3 => 1 \div 0 = 1)
====
