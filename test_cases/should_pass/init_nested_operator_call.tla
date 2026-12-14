---- MODULE init_nested_operator_call ----
VARIABLES x, y
Init == x \in {1, 2} /\ y \in BOOLEAN /\ LET F(a) == a /\ x = 1 IN F(F(y))
Next == UNCHANGED <<x, y>>
====
