---- MODULE scenario_assume_tlcset ----
EXTENDS Integers, TLC
ASSUME TLCSet(2, 9)
VARIABLE x
Init == x = 0
Next == x' = TLCGet(2)
====
