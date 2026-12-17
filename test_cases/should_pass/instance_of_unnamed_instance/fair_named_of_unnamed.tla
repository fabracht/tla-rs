---- MODULE fair_named_of_unnamed ----
EXTENDS Naturals
VARIABLES x, y
I == INSTANCE MO WITH o <- x
Flip == y' = 1 - y /\ UNCHANGED x
Init == x = 0 /\ y = 0
Next == (I!Step /\ UNCHANGED y) \/ Flip
Spec == Init /\ [][Next]_<<x, y>> /\ WF_<<x, y>>(I!Step /\ UNCHANGED y)
Done == <>(x = 3)
====
