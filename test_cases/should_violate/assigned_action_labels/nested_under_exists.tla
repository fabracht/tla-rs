---- MODULE nested_under_exists ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Up == x' > x
Down == x' < x
Next == \/ (x' = (x + 1) % 3 /\ \E k \in {1} : (k = 1 /\ (Up \/ Down)))
        \/ (x = 99 /\ x' = x)
Inv == x /= 2
====
