---- MODULE integers_as_instance_argument ----
EXTENDS Integers, TLC
VARIABLE x
P(D) == INSTANCE integers_as_instance_argument_module WITH y <- x
Init == x = 0
OfArgument == P(Nat)!Pick /\ x = 5
OfRegister == x' \in TLCGet(2) /\ x = 5
ASSUME TLCSet(2, Nat)
====
