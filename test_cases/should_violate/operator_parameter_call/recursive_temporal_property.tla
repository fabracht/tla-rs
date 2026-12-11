---- MODULE recursive_temporal_property ----
EXTENDS Integers, FiniteSets
VARIABLE x
Init == x = 0
Next == x' = (x + 1) % 3
Spec == Init /\ [][Next]_x /\ WF_x(Next)
RECURSIVE Prop(_)
Prop(k) == IF k = 0 THEN []<>(x = 5) ELSE Prop(k - 1)
Live == Prop(2)
====
