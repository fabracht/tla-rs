---- MODULE realtime_now_unassigned ----
EXTENDS RealTime
VARIABLE x
Init == x = 0
Next == x < 2 /\ x' = x + 1
====
