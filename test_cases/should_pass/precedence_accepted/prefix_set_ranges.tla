---- MODULE prefix_set_ranges ----
EXTENDS Naturals, FiniteSets, Sequences
VARIABLE x
A ++ B == {A, B}
Init == /\ x \in 0..1
        /\ SUBSET {1} \X {2} = {{}, {<<1, 2>>}}
        /\ Cardinality(SUBSET 1 .. 3) = 8
        /\ UNION {1} ++ {2} = {1, 2}
        /\ DOMAIN <<7>> \o <<8>> = {1, 2}
        /\ (SUBSET {1}) \cup {{2}} = {{}, {1}, {2}}
        /\ x \in DOMAIN <<7, 8>> \ {2}
        /\ {3} \in SUBSET 1 .. 3
Next == UNCHANGED x
====
