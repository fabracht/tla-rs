---- MODULE VL6 ----
\* VIEW with a temporal property in simulation: the behavior is
\* (0,0) (1,0) (0,1) (1,1) (0,1) ... (one successor per state). Pinned TLC's
\* simulator (LiveCheck1.constructBEGraph) links (1,0) -> (0,1) to the
\* existing product node for V = 0 without checking tableau consistency on
\* (0,1), falsely violating <>(y = 1) (docs/compat.md D-37). tlx checks
\* tableau consistency on every transition and passes, matching BFS (VL1).
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Next == \/ x = 0 /\ y = 0 /\ x' = 1 /\ y' = 0
        \/ x = 1 /\ x' = 0 /\ y' = 1
        \/ x = 0 /\ y = 1 /\ x' = 1 /\ y' = 1
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(Next)
V == x
Live == <>(y = 1)
====
