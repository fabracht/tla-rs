---- MODULE InfixInstanced ----
EXTENDS Integers
VARIABLE x
I(c) == INSTANCE InfixStepModule
INSTANCE InfixStepModule WITH c <- 1
Init == x = 0
Next == Step
P == [][I(2)!Primed = x' + 5 /\ Primed = x' + 4 /\ (1 ## 2)' = x' + 4]_x
====
