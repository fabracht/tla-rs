---- MODULE realtime_rtnow ----
EXTENDS RealTime
VARIABLE x
Init == x = 0 /\ now = 0
Next == x < 2 /\ x' = x + 1 /\ UNCHANGED now
Spec == Init /\ [][Next]_x /\ RTnow(x)
====
