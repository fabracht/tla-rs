---- MODULE bounded_int_notin ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == x > -120 /\ x' = x - 60
InvOutside == x < -100 => x \notin Int
====
