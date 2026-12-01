---- MODULE unchanged_operator_call ----
EXTENDS Naturals
VARIABLES x, z
Dbl(v) == v * 2
Pair(a, b) == <<a, b>>
Init == x = 0 /\ z = 0
Next == \/ x < 2 /\ x' = x + 1 /\ z' = z
        \/ x = 2 /\ x' = 2 /\ z' = z /\ UNCHANGED Dbl(x) /\ UNCHANGED Pair(x, z)
        \/ x = 2 /\ x' = 0 /\ z' = z /\ UNCHANGED Dbl(x)
Inv == x < 3
====
