---- MODULE named_instance_operator ----
EXTENDS Naturals
VARIABLES x, y
N == INSTANCE MG WITH dummy <- 0
Next == N!Go(x) /\ UNCHANGED y
Inv == x <= 3 /\ y <= 3
Init == x = 0 /\ y = 0
====
