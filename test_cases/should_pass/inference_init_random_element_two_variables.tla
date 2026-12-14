---- MODULE inference_init_random_element_two_variables ----
EXTENDS Integers, TLC
VARIABLES x, y
Init == x = RandomElement(1..1000) /\ y \in {1, 2}
Next == UNCHANGED <<x, y>>
====
