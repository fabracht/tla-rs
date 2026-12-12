---- MODULE bounded_nat_subseteq ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x < 200 /\ x' = x + 100
InvLarge == x > 100 => ~({x, 1} \subseteq Nat)
====
