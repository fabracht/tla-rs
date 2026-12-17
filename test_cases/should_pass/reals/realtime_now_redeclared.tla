---- MODULE realtime_now_redeclared ----
EXTENDS RealTime
VARIABLE now
Init == now = 0
Next == UNCHANGED now
====
