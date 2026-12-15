---- MODULE inference_next_random_element_two_variables ----
EXTENDS Integers, TLC
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == x = 0 /\ x' = RandomElement(1..1000) /\ y' \in {1, 2}
====
