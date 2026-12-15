---- MODULE unchanged_sum_property ----
EXTENDS Integers
VARIABLES a, b
vars == <<a, b>>
Init == a = 0 /\ b = 2
Next == a < 2 /\ a' = a + 1 /\ b' = b - 1
Spec == Init /\ [][Next]_vars
constantSum == UNCHANGED ( a + 2*(b - a) + 3*a )
Preserved == [][constantSum]_vars
====
