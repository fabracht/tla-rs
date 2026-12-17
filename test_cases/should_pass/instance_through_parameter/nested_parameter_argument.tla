---- MODULE nested_parameter_argument ----
EXTENDS Naturals
VARIABLES x, y
P(v) == INSTANCE MQ WITH t <- v
Act(w) == P(w)!Q(w)!Step /\ UNCHANGED y
Next == Act(x)
Inv == x <= 3 /\ y <= 3
Init == x = 0 /\ y = 0
====
