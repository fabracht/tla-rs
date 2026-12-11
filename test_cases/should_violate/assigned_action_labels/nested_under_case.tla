---- MODULE nested_under_case ----
EXTENDS Naturals
VARIABLE x
Init == x = 0
Up == x' > x
Down == x' < x
Next == \/ (x' = (x + 1) % 3 /\ ((CASE x >= 0 -> (Up \/ Down) [] OTHER -> FALSE) \/ x = 98))
        \/ (x = 99 /\ x' = x)
Inv == x /= 2
====
