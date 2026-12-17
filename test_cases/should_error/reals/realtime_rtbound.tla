---- MODULE realtime_rtbound ----
EXTENDS RealTime
VARIABLE x
Init == x = 0 /\ now = 0
A == x < 2 /\ x' = x + 1 /\ UNCHANGED now
Spec == Init /\ [][A]_<<x, now>>
Prop == RTBound(A, x, 0, 5)
====
