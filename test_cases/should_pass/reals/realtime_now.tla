---- MODULE realtime_now ----
EXTENDS RealTime
VARIABLE x
Init == x = 0 /\ now = 0
Next == x < 2 /\ x' = x + 1 /\ now' = now + 1
====
