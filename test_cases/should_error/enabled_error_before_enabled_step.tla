---- MODULE enabled_error_before_enabled_step ----
EXTENDS Integers, TLC
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == UNCHANGED <<x, y>>
B == (y' = 1 /\ (x % 0 = 0)) \/ y' = 2
Inv == ENABLED B
====
