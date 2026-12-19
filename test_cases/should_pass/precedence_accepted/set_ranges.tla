---- MODULE set_ranges ----
EXTENDS Integers
VARIABLE x
Init == /\ x \in (1..2) \cup (4..5)
        /\ {1} \cup {2} \cup {3} = 1..3
        /\ {1, 2} \cap {2, 3} \cap {2} = {2}
        /\ (SUBSET {1}) \cup {{2}} = {{}, {1}, {2}}
        /\ x \in DOMAIN <<7, 8, 9, 10, 11>> \ {4}
        /\ {1} \X {2} \cup {<<3, 4>>} = {<<1, 2>>, <<3, 4>>}
        /\ ~ x = 3
Next == UNCHANGED x
====
