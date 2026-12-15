---- MODULE unchanged_sum_property_violated ----
EXTENDS Integers
VARIABLES a, b
vars == <<a, b>>
Init == a = 0 /\ b = 2
Next == \/ a < 2 /\ a' = a + 1 /\ b' = b - 1
        \/ a < 2 /\ a' = a + 1 /\ UNCHANGED b
Spec == Init /\ [][Next]_vars
constantSum == UNCHANGED ( a + 2*(b - a) + 3*a )
Preserved == [][constantSum]_vars
====
