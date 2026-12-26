---- MODULE instance_parameter_named_as_import ----
EXTENDS Naturals
VARIABLE x
Holder(Num) == INSTANCE IPNIHolder WITH held <- Num
INSTANCE IPNINumber
Init == x = 0
Next == UNCHANGED x
Inv == Num = 1 /\ Holder(6)!Shown = 6
====
