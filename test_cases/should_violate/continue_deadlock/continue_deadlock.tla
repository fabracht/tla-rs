---- MODULE continue_deadlock ----
EXTENDS Naturals
VARIABLES x
Init == x = 0
Next == x < 3 /\ x' = x + 1
InvSafe == x < 2
====
