---- MODULE inference_next_exists_after_guard ----
EXTENDS Integers
VARIABLE x
Init == x = 0
Next == /\ \E i \in {0, 5} : i = 0
        /\ \E n \in {0, 1} : x' = 7 % (1 - n)
====
