---- MODULE implication_assigns_next ----
EXTENDS Integers
VARIABLES x, y, z
Init == x = 0 /\ y = 0 /\ z = 0
Next == /\ y' \in {-1, 1}
        /\ (y' > 0 => x' = 7 % y')
        /\ (y' <= 0 => x' = 0)
        /\ z' \in {0, 1}
        /\ (z' = 1 => FALSE \/ y' = 1)
====
