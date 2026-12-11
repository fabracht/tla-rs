---- MODULE LZS1 ----
\* compat.md D-37: pinned TLC's simulator (LiveCheck1) evaluates the state
\* predicates of a new non-tableau node on the previous state, so it sees
\* x = 0 at the node of x = 1 and misses that x = 0, x = 1, stuttering
\* (fairly, since Next is disabled at x = 1) violates <>[](x = 0). tlx
\* evaluates them on the node's own state (matching upstream TLC ef3417b0).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = 1
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Prop == <>[](x = 0)
====
