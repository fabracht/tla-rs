---- MODULE primed_instance_call_extended ----
EXTENDS Naturals
VARIABLES x, z
Helper == z
I == INSTANCE PrimedAlias WITH v <- x
Init == x = 0 /\ z = 0
Next == x < 3 /\ I!Alias' = x + 1 /\ UNCHANGED z
Inv == z = 0
====
