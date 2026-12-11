---- MODULE trace_json_actions ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Inc == x' = x + 1
Double == x > 0 /\ x' = x * 2
Next == Inc \/ Double
Inv == x < 3
====
