---- MODULE TupAbs ----
VARIABLE p
Next == p' = <<p[2], p[1]>>
Spec == p = <<0, 1>> /\ [][Next]_p /\ WF_p(Next)
====
