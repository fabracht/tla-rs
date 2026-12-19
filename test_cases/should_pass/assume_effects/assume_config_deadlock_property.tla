---- MODULE assume_config_deadlock_property ----
EXTENDS TLC, Integers
VARIABLE x
ASSUME PrintT(<<"deadlock", TLCGet("config").deadlock>>)
Init == x = 0
Next == x' = 1 - x
Live == <>(x = 1)
Spec == Init /\ [][Next]_x /\ WF_x(Next)
====
