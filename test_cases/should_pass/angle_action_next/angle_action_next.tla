---- MODULE angle_action_next ----
EXTENDS Naturals
VARIABLES x, y
Init == x = 0 /\ y = 0
Step == <<x < 2 /\ x' = x + 1 /\ y' = y>>_x
Stay == <<x' = x /\ y' = y>>_<<x, y>>
Flip == <<x = 2 /\ y' = 1 - y /\ x' = x>>_x
Next == Step \/ Stay \/ Flip
Inv == x <= 2
EnabledInv == (ENABLED Next) = (x < 2)
StepEnabledInv == (ENABLED Step) = (x < 2) /\ ~ENABLED Flip
====
