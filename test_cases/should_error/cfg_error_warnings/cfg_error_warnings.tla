---- MODULE cfg_error_warnings ----
EXTENDS Integers
VARIABLE x
Init == x +++ ))
Next == x' = x
InvBad == x +++ ))
Spec == Init /\ [][Next]_x /\ WF_x(Next)
Live == <>(x +++ )))
====
