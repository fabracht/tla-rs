---- MODULE named_instance_operator_parameter ----
EXTENDS Naturals
VARIABLES x, y
N == INSTANCE MG WITH dummy <- 0
Act(w) == N!Go(w) /\ UNCHANGED y
Next == Act(x)
Inv == x <= 3 /\ y <= 3
Init == x = 0 /\ y = 0
====
