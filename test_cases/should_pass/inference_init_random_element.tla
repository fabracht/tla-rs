---- MODULE inference_init_random_element ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = RandomElement(1..1000)
Next == UNCHANGED x
Inv == x \in 1..1000
====
