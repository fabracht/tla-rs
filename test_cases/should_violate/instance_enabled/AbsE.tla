---- MODULE AbsE ----
EXTENDS Naturals
VARIABLES y, w
Grow == w' = w + 1
NotEn == ~ENABLED Grow
Init == y = 0 /\ w = 0
Next == NotEn /\ y' = 1 - y /\ w' = w
Spec == Init /\ [][Next]_<<y, w>>
====
