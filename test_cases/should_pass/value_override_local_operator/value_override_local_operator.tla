---- MODULE value_override_local_operator ----
EXTENDS Naturals, VOLocalOp
VARIABLE x
Init == x = OpVal
Next == x' = x
Inv == x = 2
====
