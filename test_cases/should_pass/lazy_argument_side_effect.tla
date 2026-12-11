---- MODULE lazy_argument_side_effect ----
EXTENDS Integers, TLC
VARIABLE x
RECURSIVE First(_, _)
First(a, b) == a
ASSUME TLCSet(1, 0)
Init == x = 0
Next == UNCHANGED x
InvOnce == /\ First(TLCSet(1, TLCGet(1) + 1), 1 \div (x - x))
           /\ TLCGet(1) = 1
====
