---- MODULE reals_real_value ----
EXTENDS Reals
VARIABLE x
Init == x = Real
Next == UNCHANGED x
Inv == x = "Reals"
====
