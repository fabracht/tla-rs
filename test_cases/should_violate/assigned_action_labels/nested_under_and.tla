---- MODULE nested_under_and ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Up == x' > x
Down == x' < x
Next == \/ (x' = (x + 1) % 3 /\ ((x >= 0 /\ (Up \/ Down)) \/ x = 99))
        \/ (x = 99 /\ x' = x)
Inv == x /= 2
====
