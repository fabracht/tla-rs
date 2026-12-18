---- MODULE enabled_primed_argument_mutual_rotating_property ----
EXTENDS Naturals
VARIABLE x
RECURSIVE A(_, _, _, _), B(_, _, _, _)
A(a, b, c, n) == IF n = 0 THEN ENABLED (a = x + 1 /\ x' = 0) ELSE B(c, a, b, n - 1)
B(a, b, c, n) == A(a, b, c, n)
Step == A(1, x', 1, 2)
Init == x = 0
Act == x < 3 /\ x' = x + 1
Next == Act \/ UNCHANGED x
Spec == Init /\ [][Next]_x /\ WF_x(Act)
P == [](x < 3 => ENABLED (Act /\ ~Step))
====
