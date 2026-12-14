---- MODULE init_if_untaken_branch ----
EXTENDS Naturals, Sequences
VARIABLES y, x
Init == /\ y \in {0, 1}
        /\ \/ y = 0 /\ x = 5 \div (1 - y)
           \/ y = 1 /\ IF y = 2 THEN x \in Seq({1}) ELSE FALSE
Next == UNCHANGED <<x, y>>
====
