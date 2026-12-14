---- MODULE inference_next_random_element ----
EXTENDS Integers, TLC
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = RandomElement(1..1000)
Inv == x \in 0..1000
====
