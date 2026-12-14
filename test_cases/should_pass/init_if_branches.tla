---- MODULE init_if_branches ----
EXTENDS Integers
VARIABLES x, y
Init == /\ y \in {0, 1}
        /\ IF y = 0 THEN x = 10 ELSE x \in {20, 30}
Next == UNCHANGED <<x, y>>
====
