---- MODULE labels_on_temporal_formulas ----
EXTENDS Integers

VARIABLE x

vars == <<x>>

Init == x = 0

Next == (x < 2 /\ x' = x + 1) \/ (x = 2 /\ UNCHANGED x)

Spec == Init /\ [][Next]_vars /\ (fair :: WF_vars(Next))

Reaches == whole :: <>(x = 2)

Recurs == [](inner :: <>(x = 2))

Leads == lead :: (x = 0) ~> (x = 2)

Safe == safe :: [](x >= 0)

Both == (first :: [](x <= 2)) /\ (second :: <>(x = 1))
====
