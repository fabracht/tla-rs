---- MODULE angle_action_bound_subscript ----
EXTENDS Naturals
VARIABLES x, y
vars == <<x, y>>
Init == x = 0 /\ y = 0
A == x' = (x + 1) % 3 /\ y' = y
Flip == y' = 1 - y /\ x' = x
Wrap(v) == <<A>>_v
Inc == LET s == x IN <<A>>_s
Next == Wrap(x) \/ Flip
Spec == Init /\ [][Next]_vars /\ WF_vars(Wrap(x)) /\ WF_vars(Inc)
Live == []<>(x = 1)
ActProp == [][Wrap(x) \/ Flip]_vars
EnabledInv == (ENABLED Wrap(x)) /\ (ENABLED Inc)
====
