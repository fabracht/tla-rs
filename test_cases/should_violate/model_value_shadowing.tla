---- MODULE model_value_shadowing ----

EXTENDS Naturals

CONSTANT Proc

VARIABLE x

Threshold == 3

Init == x = 0

Next == x' = x + 1 /\ x < Threshold

Inv == x < 3

====
