---- MODULE next_constant_definition_is_a_value ----
EXTENDS Integers, TLC
VARIABLE x
G == TRUE \/ TLCSet(1, 5)
Init == x = 0 /\ TLCSet(1, 0)
Next == x < 2 /\ x' = x + 1 /\ G
Inv == TLCGet(1) = 0
====
