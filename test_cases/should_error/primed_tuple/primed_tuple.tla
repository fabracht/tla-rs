---- MODULE primed_tuple ----
EXTENDS Naturals
VARIABLES a, b, c
Init == a = 0 /\ b = 0 /\ c = 0
Flip == <<a, b>>' = <<b, a + 1>> /\ UNCHANGED c
Tick == c < 2 /\ c' = c + 1 /\ UNCHANGED <<a, b>>
Next == (b < 2 /\ Flip) \/ Tick
====
