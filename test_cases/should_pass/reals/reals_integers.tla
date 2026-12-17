---- MODULE reals_integers ----
EXTENDS Reals
VARIABLE x
Init == x = -2
Next == x < 3 /\ x' = x + 1
Inv == x >= -2 /\ -x <= 2 /\ x \div 2 \in Int /\ x % 2 \in 0..1
====
