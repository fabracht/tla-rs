---- MODULE LZS2 ----
\* compat.md D-37: as LZS1 without fairness, for <>[](x = 1). Pinned TLC's
\* LiveCheck1 sees x = 0 at x = 1 and reports an unnamed violation stuttering
\* at x = 1; tlx evaluates each node on its own state and reports Prop violated
\* by stuttering at x = 0 (matching upstream TLC ef3417b0).
EXTENDS Naturals
VARIABLE x
Init == x = 0
Next == x = 0 /\ x' = 1
Spec == Init /\ [][Next]_x
Prop == <>[](x = 1)
====
