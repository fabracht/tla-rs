---- MODULE parameterized_instance_labels ----
VARIABLE x
I(c) == INSTANCE PILStep
Init == x = 0
Next == (x' \in {0, 1} /\ (\E k \in {1, 2} : I(1)!Step(k))) \/ (x' = 5 /\ FALSE)
====
